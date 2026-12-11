# A378259: G.f. satisfies A(x) = Sum_{n>=1} A(x^(2*n))/A(x^n), with A(0) = 0 and A'(0) = 1.

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a378259`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A378259
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: a(n) == 2 (mod 4) iff n = 2^k + 1 for some k >= 0; elsewhere, a(n) is divisible by 4 for n > 1.

## Exact Lean target

Declared as `OMA.S_oeis_a378259.main` in module `OMAStatements.S_oeis_a378259`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a378259.lean`; the target is at line 0):

```lean
theorem main : ∀ B : PowerSeries ℤ, constantCoeff B = 0 → coeff 1 B = 1 →
    B * scaledRatio B = scaledSquareSubstitution B → ∀ n : ℕ, 1 < n →
      ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
        (¬ specialIndex n → (4 : ℤ) ∣ coeff n B)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a378259

theorem OMA.solution : type_of% @OMA.S_oeis_a378259.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a378259

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378259.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a378259` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a378259.main` except through `type_of% @OMA.S_oeis_a378259.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
