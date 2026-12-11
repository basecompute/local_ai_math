# A220898: Number of primitive maps on n edges.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a220898`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A220898
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: 2*(n+1)*(2*n+1)*a(n) +(-15*n^2+19*n-8)*a(n-1) -2*(21*n-22)*(n-2)*a(n-2) -23*(n-2)*(n-3)*a(n-3)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a220898.main` in module `OMAStatements.S_oeis_a220898`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a220898.lean`; the target is at line 0):

```lean
theorem main : ∀ T G : ℚ⟦X⟧, (1 + X) * T = (1 + X) + X * T ^ 3 →
    G = T * (3 - T) →
    coeff 0 G = 2 →
    ∀ n : ℕ, 3 ≤ n →
      (2 + 6 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-8 + 19 * (n : ℚ) - 15 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-88 + 128 * (n : ℚ) - 42 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-138 + 115 * (n : ℚ) - 23 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a220898

theorem OMA.solution : type_of% @OMA.S_oeis_a220898.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a220898

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a220898.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a220898` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a220898.main` except through `type_of% @OMA.S_oeis_a220898.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
