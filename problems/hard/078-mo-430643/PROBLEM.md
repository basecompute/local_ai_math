# An arithmetic inequality

- **Difficulty tier:** HARD
- **Problem id:** `mo-430643`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/430643
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Let $r=p_1^{a_1}\cdot p_2^{a_2}\cdots p_\ell^{a_\ell}$ be a positive integer, where $p_1,\ldots,p_\ell$ are distinct primes and $a_1,\ldots,a_\ell$ are at least $2$. I have a huge computational evidence that
$$\prod_{i=1}^\ell p_i^{\frac{a_i^2}{4}}\le r^{\frac{\log_2 r}{4}+1-\ell},$$
except when $r\in \{36,72,900\}$. However, I have no clue in how to prove that. Morally, in my opinion, it does make sense. When $\ell=1$, the worse case is when $p_1=2$ and in that case one has equality here. However, as $\ell$ increases, $r^{\log_2r/4}$ is a large upper estimate of the left and side and hence it is conceivable that one can shave off a $r^{1-\ell}$.

Indeed, if $a_1$ is the largest of the $a_i$s, then
$$\prod_{i=1}^\ell p_i^{\frac{a_i^2}{4}}\le \left(\prod_{\ell=1}^\ell p_i^{a_i}\right)^{\frac{a_1}{4}}=r^{\frac{a_1}{4}}\le r^{\frac{\log_2r}{4}},$$
regardless of the assumption $a_i\ge 2$. Therefore, the real question is whether one can shave off $r^{1-\ell}$ when $a_1,\ldots,a_\ell\ge 2$.

## Exact Lean target

Declared as `OMA.S_mo_430643.main` in module `OMAStatements.S_mo_430643`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_430643.lean`; the target is at line 0):

```lean
theorem main : ∀ (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ),
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ a p) →
    r = (∏ p ∈ s, p ^ a p) →
    r ∉ ({36, 72, 900} : Finset ℕ) →
    (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4)) ≤
      (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_430643

theorem OMA.solution : type_of% @OMA.S_mo_430643.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_430643

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430643.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_430643` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_430643.main` except through `type_of% @OMA.S_mo_430643.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
