# A122122: a(0) = 1; for n>0, a(n) = 2*(n+2)*4^(n-2)-(n/4)*((3-4*n)/(1-2*n))*binomial(2*n,n).

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a122122`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A122122
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics

## Statement

Conjecture: n*(4*n^2-21*n+19)*a(n) +2*(-16*n^3+80*n^2-77*n+3)*a(n-1) +8*(2*n-3)*(4*n^2-13*n+2)*a(n-2)=0. · Conjecture: n*a(n) +2*(-4*n-1)*a(n-1) +72*a(n-2) +32*(4*n-15)*a(n-3) +128*(-2*n+7)*a(n-4)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a122122.main` in module `OMAStatements.S_oeis_a122122`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a122122.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (n : ℚ) * (4 * (n : ℚ) ^ 2 - 21 * n + 19) * a (n + 1)
        + 2 * (-16 * (n : ℚ) ^ 3 + 80 * (n : ℚ) ^ 2 - 77 * n + 3) * a n
        + 8 * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) ^ 2 - 13 * n + 2) * a (n - 1) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * a (n + 1) + 2 * (-4 * (n : ℚ) - 1) * a n + 72 * a (n - 1)
        + 32 * (4 * (n : ℚ) - 15) * a (n - 2) + 128 * (-2 * (n : ℚ) + 7) * a (n - 3) = 0)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a122122

theorem OMA.solution : type_of% @OMA.S_oeis_a122122.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a122122

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a122122.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a122122` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a122122.main` except through `type_of% @OMA.S_oeis_a122122.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
