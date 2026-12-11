# A152661: Number of permutations of [n] for which the first two entries have the same parity (n>=2).

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a152661`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A152661
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics

## Statement

Conjecture: (-n+3)*a(n) + 2*(n-2)*a(n-1) + (n-1)*(n-2)*(n-3)*a(n-2) = 0. · Conjecture: a(n) = 2*A077613(n-1).

## Exact Lean target

Declared as `OMA.S_oeis_a152661.main` in module `OMAStatements.S_oeis_a152661`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a152661.lean`; the target is at line 0):

```lean
theorem main :
    (∀ t : ℕ, (-((t : ℤ) + 1)) * sameParity (t + 4) +
      2 * ((t : ℤ) + 2) * sameParity (t + 3) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * sameParity (t + 2) = 0) ∧
    (∀ t : ℕ, sameParity (t + 2) = 2 * evenOddPairs (t + 1))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a152661

theorem OMA.solution : type_of% @OMA.S_oeis_a152661.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a152661

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a152661.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a152661` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a152661.main` except through `type_of% @OMA.S_oeis_a152661.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
