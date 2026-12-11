# A289873: Related to perfect Wichmann rulers: a(n) = ( n^2 - (mod(n, 6) - 3)^2 ) / 3.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a289873`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A289873
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

G.f.: x^2*(1 + x - x^2)*(1 + x^2 - x^3 + 2*x^4 + x^5) / ((1 - x)^3*(1 + x)*(1 - x + x^2)*(1 + x + x^2)) (conjectured).

## Exact Lean target

Declared as `OMA.S_oeis_a289873.main` in module `OMAStatements.S_oeis_a289873`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a289873.lean`; the target is at line 0):

```lean
theorem main :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else a n) *
        ((1 - X) ^ 3 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      X ^ 2 * (1 + X - X ^ 2) * (1 + X ^ 2 - X ^ 3 + 2 * X ^ 4 + X ^ 5)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a289873

theorem OMA.solution : type_of% @OMA.S_oeis_a289873.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a289873

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289873.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a289873` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a289873.main` except through `type_of% @OMA.S_oeis_a289873.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
