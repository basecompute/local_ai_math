#!/usr/bin/env python3
"""`./lean <file>`: compile a scratch file in the formal-conjectures environment (no lint), with a timeout."""
import os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FC = os.environ.get("MATH_LOCAL_FC", os.path.join(ROOT, "lean", "formal-conjectures"))

if len(sys.argv) != 2:
    sys.exit("usage: ./lean <file.lean>")
path = os.path.abspath(sys.argv[1])
if not os.path.exists(path):
    sys.exit(f"no such file: {sys.argv[1]}")
timeout = int(os.environ.get("MATH_LOCAL_LEAN_TIMEOUT", "300"))
try:
    p = subprocess.run(["lake", "env", "lean", path], cwd=FC, capture_output=True, text=True, timeout=timeout)
except subprocess.TimeoutExpired:
    sys.exit(f"timeout: compilation took over {timeout}s")
out = ((p.stdout or "") + (p.stderr or "")).replace(path, os.path.basename(path))
print(out[-20000:] if out.strip() else "(compiled with no messages)")
sys.exit(p.returncode)
