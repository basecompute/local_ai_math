# A131935: a(n) is the number of Khalimsky-continuous functions with four-point codomain and an n-point range.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a131935`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A131935
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Jan 13 2018: G.f.: x*(4 + 3*x - 4*x^2 - x^3) / (1 - x - 3*x^2 + x^3 + x^4). a(n) = a(n-1) + 3*a(n-2) - a(n-3) - a(n-4) for n>4. [Since we have an explicit set of recurrences that produce a(n), it should be straightforward to prove these conjectures. - N. J. A. Sloane, Jan 14 2018]

## Exact Lean target

Declared as `OMA.S_oeis_a131935.main` in module `OMAStatements.S_oeis_a131935`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a131935.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : Nat, 1 ≤ n →
      a (n + 4) + a (n + 1) + a n = a (n + 3) + 3 * a (n + 2)) ∧
    (∀ n : Nat,
      productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] n = numeratorCoeff n)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a131935

theorem OMA.solution : type_of% @OMA.S_oeis_a131935.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a131935

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131935.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a131935` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a131935.main` except through `type_of% @OMA.S_oeis_a131935.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
