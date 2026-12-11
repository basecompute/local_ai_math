# A203166: (n-1)-st elementary symmetric function of the first n terms of (1,2,3,4,5,1,2,3,4,5,...)=A010884.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a203166`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A203166
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: G.f. x*(1+3*x+11*x^2+50*x^3+274*x^4+154*x^5+188*x^6+324*x^7+576*x^8) / (-1+120*x^5)^2 with a(n) = 240*a(n-5) -14400*a(n-10).

## Exact Lean target

Declared as `OMA.S_oeis_a203166.main` in module `OMAStatements.S_oeis_a203166`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a203166.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, 10 < n → a n = 240 * a (n-5) - 14400 * a (n-10)) ∧
    ((1 - C 120 * X^5 : ℤ⟦X⟧)^2 * mk a = X^1 + C 3 * X^2 + C 11 * X^3 + C 50 * X^4 + C 274 * X^5 + C 154 * X^6 + C 188 * X^7 + C 324 * X^8 + C 576 * X^9)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a203166

theorem OMA.solution : type_of% @OMA.S_oeis_a203166.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a203166

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203166.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a203166` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a203166.main` except through `type_of% @OMA.S_oeis_a203166.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
