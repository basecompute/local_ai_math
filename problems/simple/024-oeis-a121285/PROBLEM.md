# A121285: a(0) = 1; for n>0, a(n) = (n+3)*2^(n-2)-n*binomial(n-1, floor( (n-1)/2 ))-(n-1)*binomial(n-2,floor((n-2)/2)).

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a121285`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A121285
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics

## Statement

Conjecture: -(n-1)*(3*n^2-27*n+56)*a(n) +2*(n-5)*(3*n^2-12*n+5)*a(n-1) +4*(3*n^3-33*n^2+110*n-118)*a(n-2) -8*(n-3)*(3*n^2-21*n+32)*a(n-3)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a121285.main` in module `OMAStatements.S_oeis_a121285`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a121285.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 3 ≤ n →
    -((n : ℚ) - 1) * (3 * (n : ℚ) ^ 2 - 27 * (n : ℚ) + 56) * a n
      + 2 * ((n : ℚ) - 5) * (3 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * a (n - 1)
      + 4 * (3 * (n : ℚ) ^ 3 - 33 * (n : ℚ) ^ 2 + 110 * (n : ℚ) - 118) * a (n - 2)
      - 8 * ((n : ℚ) - 3) * (3 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 32) * a (n - 3) = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a121285

theorem OMA.solution : type_of% @OMA.S_oeis_a121285.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a121285

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121285.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a121285` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a121285.main` except through `type_of% @OMA.S_oeis_a121285.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
