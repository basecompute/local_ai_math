# A304030: a(n) is the number of steps at which the Collatz ('3x+1') trajectory of n crosses its initial value, or -1 if the number of crossi

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a304030`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A304030
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Some treatments of the Collatz conjecture view trajectories as starting to cycle when they reach 1, continuing with 4, 2, 1, 4, 2, 1, ..., while others view trajectories as terminating as soon as 1 is reached; this sequence treats trajectories as terminating at 1. · If the Collatz conjecture is true, then for n > 1, a(n) == n (mod 2). · If there exists any number n whose Collatz trajectory enters a cycle that includes values above and below n, then the number of crossings would be infinite. If the Collatz conjecture is true, then there exists no such value of n.

## Exact Lean target

Declared as `OMA.S_oeis_a304030.main` in module `OMAStatements.S_oeis_a304030`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a304030.lean`; the target is at line 0):

```lean
theorem main : (∀ m : ℕ, 1 ≤ m → ∃ t, x m t = 1) →
    ∀ n : ℕ, 1 < n → crossings n % 2 = n % 2
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a304030

theorem OMA.solution : type_of% @OMA.S_oeis_a304030.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a304030

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a304030.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a304030` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a304030.main` except through `type_of% @OMA.S_oeis_a304030.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
