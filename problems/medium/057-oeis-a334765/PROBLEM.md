# A334765: Numbers m such that the numbers of 1's in the binary expansion of m equals the negative sum of balanced ternary trits of m.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a334765`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A334765
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

a(116) = 32770, a(117) = 32771 and a(118) = 32772 is the first time that three consecutive numbers appear in this sequence. Conjecture: There is no occurrence of four or more consecutive numbers. Tested by exhaustive search up to a(n) = 3^26.

## Exact Lean target

Declared as `OMA.S_oeis_a334765.main` in module `OMAStatements.S_oeis_a334765`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a334765.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, ¬ (∀ i : Fin 4, digitMatch (n+i.val) = true)) ∧
    (∀ i : Fin 3, digitMatch (32770+i.val) = true) ∧
    (∀ n : Fin 32770, ¬ (∀ i : Fin 3, digitMatch (n.val+i.val) = true)) ∧
    (List.range 32770).countP digitMatch = 115
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a334765

theorem OMA.solution : type_of% @OMA.S_oeis_a334765.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a334765

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334765.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a334765` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a334765.main` except through `type_of% @OMA.S_oeis_a334765.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
