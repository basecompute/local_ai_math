# Determinant related to a union-closed family of sets

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-503562`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/503562
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics, General Algebra

## Statement

Let $\mathcal{F} = \{A_1, \ldots, A_n\}$ be a union-closed family of sets with universe $\bigcup_{i=1}^n A_i = [q] = \{1, \ldots, q\}$.

Let $M = [m_{ij}]$ be the $n \times n$ matrix with $m_{ij} = \prod_{k \in A_i \cup A_j} x_k$.

For $k \in [q]$ let $f(k)$ be the frequency in $\mathcal{F}$ of $k$, i.e. the number of sets in $\mathcal{F}$ that contain $k$.

Experimentally, it seems that:

$$\det(M) = P(x_1, \ldots, x_q) \prod_{k = 1}^q x_k^{f(k)}$$

and $x_1, \ldots, x_q$ do not divide $P(x_1, \ldots, x_q)$.

For example if $\mathcal{F} = \mathcal{P}([3])$ then:

$$\det(M) = x_1^4x_2^4x_3^4(x_1 - 1)^4(x_2 - 1)^4(x_3 - 1)^4$$

if $\mathcal{F} = \{\{1\},\{1,2\},\{1,2,3\}\}$ then:

$$\det(M) = x_1^3x_2^2x_3(x_2 - 1)(x_3 - 1)$$

if $\mathcal{F} = \{\emptyset,\{1,2\},\{1,3\},\{2,3\},\{1,2,3\}\}$ then:

$$\det(M) = -x_1^3x_2^3x_3^3(x_1 - 1)(x_2 - 1)(x_3 - 1)(2x_1x_2x_3 - x_1x_2 - x_1x_3 - x_2x_3 + 1)$$

I suppose that the determinant formula could be derivable from the Dedekind-Frobenius determinant, Lindström–Wilf formula (see e.g. Theorem 3.1 in GCD MATRICES, POSETS, AND NONINTERSECTING PATHS by ERCAN ALTINISIK, BRUCE E. SAGAN, AND NAIM TUGLU) or some related theorems.

I would like …

## Exact Lean target

Declared as `OMA.S_mo_503562.main` in module `OMAStatements.S_mo_503562`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_503562.lean`; the target is at line 0):

```lean
theorem main :
    ∀ (n q : ℕ) (A : Fin n → Finset (Fin q)),
    Function.Injective A →
    (∀ i j, ∃ t, A t = A i ∪ A j) →
    (∀ k : Fin q, ∃ i, k ∈ A i) →
    ∃ P : MvPolynomial (Fin q) ℤ,
      (unionMatrix A).det = P * (∏ k, MvPolynomial.X k ^ frequency A k) ∧
      ∀ k : Fin q, ¬ MvPolynomial.X k ∣ P
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_503562

theorem OMA.solution : type_of% @OMA.S_mo_503562.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_503562

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503562.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_503562` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_503562.main` except through `type_of% @OMA.S_mo_503562.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
