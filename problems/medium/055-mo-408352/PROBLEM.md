# Vector of only ones by activating the bits

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-408352`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/408352
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory, Combinatorics

## Statement

Take any binary vector of length $4n+1$ with $n\geqslant0$. We can activate any bits. When a bit is activated, neighboring bits change their values $0$ -> $1$, $1$ -> $0$. Our goal is to turn the original binary vector into a vector of only ones by activating the bits.

Then I conjecture that if the value of the binary vector belongs to A158705, this is possible for a maximum of $4n+1$ activations. Here A158705 is nonnegative integers with an odd number of even powers of $2$ in their base-$2$ representation.

Similarly for any binary vector of length $4n+3$ with $n\geqslant0$ I conjecture that if the value of the binary vector belongs to A158704, this is possible for a maximum of $4n+3$ activations. Here A158704 is nonnegative integers with an even number of even powers of $2$ in their base-$2$ representation.

Is there a way to prove it?

## Exact Lean target

Declared as `OMA.S_mo_408352.main` in module `OMAStatements.S_mo_408352`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_408352.lean`; the target is at line 0):

```lean
theorem main :
    (∀ (n : ℕ) (bits : ℕ → ZMod 2), evenParity (4 * n + 1) bits = 1 →
      reachable (4 * n + 1) bits) ∧
    (∀ (n : ℕ) (bits : ℕ → ZMod 2), evenParity (4 * n + 3) bits = 0 →
      reachable (4 * n + 3) bits)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_408352

theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_408352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408352.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_408352` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_408352.main` except through `type_of% @OMA.S_mo_408352.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
