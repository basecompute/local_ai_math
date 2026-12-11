# A273400: a(n) = Catalan(Catalan(Catalan(n))).

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a273400`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A273400
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture. The number of digits of a(n) grows asymptotically faster than Catalan(n), i.e., only a finite number of terms of a(n) has the number of digits less than the value of Catalan(n).

## Exact Lean target

Declared as `OMA.S_oeis_a273400.main` in module `OMAStatements.S_oeis_a273400`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a273400.lean`; the target is at line 0):

```lean
theorem main : {n : ℕ | (Nat.digits 10 (a n)).length < catalan n}.Finite
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a273400

theorem OMA.solution : type_of% @OMA.S_oeis_a273400.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a273400

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273400.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a273400` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a273400.main` except through `type_of% @OMA.S_oeis_a273400.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
