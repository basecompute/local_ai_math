# A071282: Denominators of Peirce sequence of order 3.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a071282`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A071282
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Mar 29 2017: G.f.: (3*x^5 + 2*x^4 + 3*x^3 + x^2 + 3*x + 2)/(1 - x^6). a(n) = a(n-6) for n>5.

## Exact Lean target

Declared as `OMA.S_oeis_a071282.main` in module `OMAStatements.S_oeis_a071282`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a071282.lean`; the target is at line 0):

```lean
theorem main : ∀ i : ℕ, denominatorAt 3 i = ([2, 3, 1, 3, 2, 3] : List ℕ)[i % 6]!
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a071282

theorem OMA.solution : type_of% @OMA.S_oeis_a071282.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a071282

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071282.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a071282` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a071282.main` except through `type_of% @OMA.S_oeis_a071282.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
