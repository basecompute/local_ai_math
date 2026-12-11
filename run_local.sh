#!/usr/bin/env bash
# Reproduce the experiment on your own Mac: serve Qwen3.8-Flash-Next locally with Superfluid (BaseRT runtime),
# point the Pi agent at it, and run the harness on the problems in this repository.
#
#   ./run_local.sh                    # all three tiers (simple, medium, hard)
#   ./run_local.sh simple             # one tier: simple | medium | hard
#   ./run_local.sh medium --only 035  # extra arguments go to harness/run.py (--only, --no-dashboard, ...)
#
# Environment overrides:
#   SF_MODEL      model to serve            [basecompute/Qwen3.8-Flash-Next-BaseQuant-V1]
#   SF_PORT       HTTP port of the server   [8453]
#   KEEP_SERVER=1 leave the server running when the script exits
#
# The weights are about 140 GB and are downloaded on first use, so you need a Mac with enough unified memory to
# hold them plus the KV cache for 10 parallel agents (we used a Mac Studio). Runs are resumable: after Ctrl-C,
# run the same command again and finished problems are skipped.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"
SF_MODEL="${SF_MODEL:-basecompute/Qwen3.8-Flash-Next-BaseQuant-V1}"
SF_PORT="${SF_PORT:-8453}"
FC_COMMIT=9097e2f90e66d2f6244209cb1c07f7120d17ec53
TIER="${1:-all}"; [ $# -gt 0 ] && shift
case "$TIER" in simple|medium|hard|all) ;; *) echo "usage: $0 [simple|medium|hard|all] [run.py options]"; exit 2;; esac

say() { printf '\n==> %s\n' "$*"; }
need() { command -v "$1" >/dev/null 2>&1 || { echo "missing: $1. $2"; exit 1; }; }
need python3 "Install Python 3."
need git "Install git (xcode-select --install)."
need curl "Install curl."

# ---------------------------------------------------------------- 1. Superfluid (serves the model with BaseRT)
export PATH="$HOME/.local/bin:$PATH"
if ! command -v superfluid >/dev/null 2>&1; then
  say "Installing Superfluid"
  curl -LsSf https://basecompute.co/sf/install.sh | sh
  export PATH="$HOME/.local/bin:$PATH"
fi
need superfluid "The Superfluid installer did not put it on PATH; open a new shell and try again."

# ---------------------------------------------------------------- 2. Pi coding agent
if ! command -v pi >/dev/null 2>&1; then
  need brew "Install Homebrew (https://brew.sh), or install the Pi coding agent yourself."
  say "Installing the Pi coding agent"
  brew install pi-coding-agent
fi
echo "pi $(pi --version 2>/dev/null || echo '?') (the published runs used 0.85.1)"

# ---------------------------------------------------------------- 3. Lean + formal-conjectures + the problem statements
FC="${MATH_LOCAL_FC:-$ROOT/lean/formal-conjectures}"
export MATH_LOCAL_FC="$FC"
if ! command -v lake >/dev/null 2>&1; then
  say "Installing elan (the Lean toolchain manager)"
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi
if [ ! -f "$FC/.oma-ready" ]; then
  say "Setting up formal-conjectures at $FC (Mathlib cache download and build; this takes a while once)"
  [ -d "$FC/.git" ] || git clone https://github.com/google-deepmind/formal-conjectures "$FC"
  git -C "$FC" checkout -q "$FC_COMMIT"
  git -C "$FC" apply --check "$ROOT/lean/lakefile.patch" 2>/dev/null && git -C "$FC" apply "$ROOT/lean/lakefile.patch"
  rm -rf "$FC/OMAStatements" && cp -R "$ROOT/lean/OMAStatements" "$FC/OMAStatements"
  (cd "$FC" && lake exe cache get && lake build OMAStatements)
  touch "$FC/.oma-ready"
fi

# ---------------------------------------------------------------- 4. Serve the model
BASE="http://127.0.0.1:$SF_PORT/v1"
SF_PID=""
cleanup() {
  if [ -n "$SF_PID" ] && [ "${KEEP_SERVER:-0}" != 1 ]; then
    echo "stopping superfluid (pid $SF_PID)"; kill "$SF_PID" 2>/dev/null || true
  fi
}
trap cleanup EXIT INT TERM
mkdir -p "$ROOT/runs"
if curl -sf "$BASE/models" >/dev/null 2>&1; then
  echo "A server is already answering on $BASE; using it (it must be serving $SF_MODEL)."
else
  say "Serving $SF_MODEL with Superfluid (BaseRT) on $BASE; log: runs/superfluid.log"
  # --max-batch 10: one decode lane per parallel agent (concurrency 10 in the run configs)
  superfluid serve "$SF_MODEL" --runtime basert --port "$SF_PORT" --max-batch 10 >"$ROOT/runs/superfluid.log" 2>&1 &
  SF_PID=$!
  echo -n "waiting for the server (the first start downloads the weights)"
  until curl -sf "$BASE/models" >/dev/null 2>&1; do
    kill -0 "$SF_PID" 2>/dev/null || { echo; echo "superfluid exited; see runs/superfluid.log"; tail -20 "$ROOT/runs/superfluid.log"; exit 1; }
    echo -n "."; sleep 10
  done
  echo " up"
fi

# The id the server answers to, and its context window if it reports one.
read -r MODEL_ID CTX < <(curl -sf "$BASE/models" | python3 -c '
import json, sys
m = json.load(sys.stdin)["data"][0]
meta = m.get("meta") or {}               # superfluid reports the per-lane window as meta.n_ctx
ctx = meta.get("n_ctx") or next((m[k] for k in ("context_length", "context_window", "max_context", "max_model_len")
                                 if m.get(k)), 262144)
print(m["id"], ctx)')
echo "model id: $MODEL_ID, context window: $CTX"

# ---------------------------------------------------------------- 5. Register the server with Pi as provider "local"
python3 - "$BASE" "$MODEL_ID" "$CTX" <<'EOF'
import json, os, sys
base, model, ctx = sys.argv[1], sys.argv[2], int(sys.argv[3])
path = os.path.expanduser("~/.pi/agent/models.json")
os.makedirs(os.path.dirname(path), exist_ok=True)
cfg = json.load(open(path)) if os.path.exists(path) else {}
cfg.setdefault("providers", {})["local"] = {          # other providers in the file are left untouched
    "baseUrl": base, "api": "openai-completions", "apiKey": "none",
    "models": [{"id": model, "contextWindow": ctx, "input": ["text"]}]}
json.dump(cfg, open(path, "w"), indent=2)
print(f"pi provider 'local' -> {base} ({model}) in {path}")
EOF

# ---------------------------------------------------------------- 6. Run the harness with the published settings
run_tier() {  # $1 tier, $2 published config, then extra run.py options
  local tier="$1" pub="$2"; shift 2
  local cfg="$ROOT/runs/repro-$tier.config.json"
  python3 - "$pub" "$cfg" "$MODEL_ID" <<'EOF'
import json, sys
c = json.load(open(sys.argv[1]))
c["pi"]["model"] = sys.argv[3]          # the id the local server answers to; everything else as published
json.dump(c, open(sys.argv[2], "w"), indent=2)
EOF
  say "Tier $tier (settings from ${pub#$ROOT/})"
  python3 "$ROOT/harness/run.py" --config "$cfg" --run "repro-$tier" --tier "$tier" "$@"
}
EXTRA=("$@")
for t in simple medium hard; do
  [ "$TIER" = all ] || [ "$TIER" = "$t" ] || continue
  if [ "$t" = hard ]; then conf="$ROOT/runs/hard/config.json"; else conf="$ROOT/runs/simple-medium/config.json"; fi
  run_tier "$t" "$conf" ${EXTRA[@]+"${EXTRA[@]}"}
done

say "Done. Results: runs/repro-<tier>/ (state.json, attempts/). Compare with results/problems.csv."
