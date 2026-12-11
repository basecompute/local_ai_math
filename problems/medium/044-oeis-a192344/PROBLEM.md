# A192344: Constant term of the reduction of n-th polynomial at A161516 by x^2->x+1.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a192344`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A192344
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra

## Statement

Conjecture a(n) = 2*a(n-1)+10*a(n-2)-6*a(n-3)-9*a(n-4). G.f.: -(5*x^2+2*x-1) / (9*x^4+6*x^3-10*x^2-2*x+1). [Colin Barker, Nov 22 2012]

## Exact Lean target

Declared as `OMA.S_oeis_a192344.main` in module `OMAStatements.S_oeis_a192344`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a192344.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, 4 < n →
      a n = 2 * a (n - 1) + 10 * a (n - 2) - 6 * a (n - 3) - 9 * a (n - 4)) ∧
    PowerSeries.mk (fun n => (a (n + 1) : ℚ)) = G
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a192344

theorem OMA.solution : type_of% @OMA.S_oeis_a192344.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a192344

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192344.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a192344` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a192344.main` except through `type_of% @OMA.S_oeis_a192344.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
