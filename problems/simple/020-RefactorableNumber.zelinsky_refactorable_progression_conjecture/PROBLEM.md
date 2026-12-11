# Zelinsky's Conjecture (2002, Conjecture 32)

- **Difficulty tier:** SIMPLE
- **Problem id:** `RefactorableNumber.zelinsky_refactorable_progression_conjecture`
- **Source:** Wikipedia (research open) — https://en.wikipedia.org/wiki/Refactorable_number
- **Lean statement:** from google-deepmind/formal-conjectures
- **Fields:** Number Theory

## Statement

**Zelinsky's Conjecture (2002, Conjecture 32):** Every arithmetic progression of positive
integers containing a refactorable number contains infinitely many; equivalently, for every modulus
$m \ge 1$ and refactorable $n_0$, some refactorable $n > n_0$ satisfies $n \equiv n_0 \pmod m$.

## Exact Lean target

Declared as `RefactorableNumber.zelinsky_refactorable_progression_conjecture` in module `FormalConjectures.Wikipedia.RefactorableNumber`
(file `Upstream.lean` in this folder is a copy of `FormalConjectures/Wikipedia/RefactorableNumber.lean`; the target is at line 76):

```lean
theorem zelinsky_refactorable_progression_conjecture :
    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import FormalConjectures.Wikipedia.RefactorableNumber

theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  ...
```

or, if the statement is false:

```lean
import FormalConjectures.Wikipedia.RefactorableNumber

theorem OMA.disproof : ¬ (type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import FormalConjectures.Wikipedia.RefactorableNumber` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `RefactorableNumber.zelinsky_refactorable_progression_conjecture` except through `type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
