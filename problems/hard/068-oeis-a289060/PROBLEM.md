# A289060: a(n) = 3*a(n-1) - 3*a(n-2) + *a(n-3) for n >= 8, where a(0) = 2, a(1) = 4, a(2) = 7, a(3) = 11, a(4) = 17, a(5) = 25, a(6) = 36, a

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a289060`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A289060
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate of the mapping 00->0010, 01->010, 10->011, starting with 00; see A289057.

## Exact Lean target

Declared as `OMA.S_oeis_a289060.main` in module `OMAStatements.S_oeis_a289060`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a289060.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a289060

theorem OMA.solution : type_of% @OMA.S_oeis_a289060.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a289060

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289060.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a289060` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a289060.main` except through `type_of% @OMA.S_oeis_a289060.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
