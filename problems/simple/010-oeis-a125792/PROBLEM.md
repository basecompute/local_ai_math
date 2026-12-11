# A125792: Column 2 of table A125790; also equals row sums of matrix power A078121^2.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a125792`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A125792
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra

## Statement

From Benedict W. J. Irwin, Nov 16 2016: Conjecture: a(n+1) = Sum{i1=1..3} Sum{i2=1..2*i1-1} ... Sum{in=1..2*i(n-1)-1} (2*in - 1). For example: a(2) = Sum{i=1..3} 2*i-1. a(3) = Sum{i=1..3} Sum{j=1..2*i-1} 2*j-1. a(4) = Sum{i=1..3} Sum{j=1..2*i-1} Sum_{k=1..2*j-1} 2*k-1.

## Exact Lean target

Declared as `OMA.S_oeis_a125792.main` in module `OMAStatements.S_oeis_a125792`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a125792.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 1 ≤ n → a (n + 1) = N n 3
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a125792

theorem OMA.solution : type_of% @OMA.S_oeis_a125792.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a125792

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125792.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a125792` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a125792.main` except through `type_of% @OMA.S_oeis_a125792.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
