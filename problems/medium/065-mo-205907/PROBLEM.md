# Degree of Chebyshev polynomial necessary

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-205907`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/205907
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Harmonic Analysis

## Statement

In general, given $0<a<1$, I want to find a polynomial $f(x)\in\Bbb R[x]$ such that $f(x)\in[1-\frac{a}2,1+\frac{a}2]$ at every $x\in[1-a,1+a]$ and $f(0)=0$. What is minimum degree that is needed and maximum degree that will suffice?

## Exact Lean target

Declared as `OMA.S_mo_205907.main` in module `OMAStatements.S_mo_205907`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_205907.lean`; the target is at line 0):

```lean
theorem main : ∀ a : ℝ, 0<a → a<1 → ∀ d : ℕ,
    (∃ f : ℝ[X], f.natDegree ≤ d ∧ f.eval 0 = 0 ∧
      ∀ x ∈ Set.Icc (1-a) (1+a), f.eval x ∈ Set.Icc (1-a/2) (1+a/2)) ↔
    ⌈Real.arcosh (2/a) / Real.arcosh (1/a)⌉₊ ≤ d
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_205907

theorem OMA.solution : type_of% @OMA.S_mo_205907.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_205907

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_205907.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_205907` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_205907.main` except through `type_of% @OMA.S_mo_205907.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
