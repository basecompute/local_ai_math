# Distance between unitary and anti-unitary matrices

- **Difficulty tier:** HARD
- **Problem id:** `mo-442655`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/442655
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra, Logic & Foundations

## Statement

This question is related to the previous post, "A question about unitary and anti-unitary matrices". Following the suggestion of LSpice, I am posting it as a separate question, as it might be of independent interest.

Let $\mathcal{U}(n)$ and $\tilde{\mathcal{U}}(n)$ denote the subspaces of $\mathbf{C}^{n\times n}$ formed by the unitary and the anti-unitary matrices, respectively.

The question is: how separated are $\mathcal{U}(n)$
and $\tilde{\mathcal{U}}(n)$, when seen as subspaces of $O(2n)$?

More precisely, what is the value of

$$d({\mathcal U}(n),\tilde{\mathcal U}(n))=\inf{\lVert U-\tilde{U}\rVert},$$

where the infimum is taken over $U\in \mathcal{U}(n)$ and $\tilde U\in \tilde{\mathcal{U}}(n)$, denoting by $\lVert U\rVert$ the operator norm of $U$ for the euclidean norm in $\mathbf R^{2n}$?

It is shown below that $d({\mathcal U}(n),\tilde{\mathcal U}(n))\ge \sqrt{2}$. It would be interesting to know if an exact determination is known or can be obtained, and how it depends on $n$.

## Exact Lean target

Declared as `OMA.S_mo_442655.main` in module `OMAStatements.S_mo_442655`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_442655.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 0 < n →
    IsLeast (radii n) (if Even n then Real.sqrt 2 else 2)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_442655

theorem OMA.solution : type_of% @OMA.S_mo_442655.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_442655

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442655.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_442655` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_442655.main` except through `type_of% @OMA.S_mo_442655.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
