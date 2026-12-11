# Frobenius inner product of a zero line-sum matrix and a doubly stochastic matrix

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-363072`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/363072
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics, General Algebra

## Statement

Let $A$, $B$ be two $n\times n$ real matrices.

Let $A$ be a zero line-sum matrix where each row sum and each column sum equals zero, i.e., $$\sum_{i=1}^{n}a_{ij}=\sum_{j=1}^{n}a_{ij}=0 $$ (it seems there is no name for such matrix, see Name for matrices with vanishing row and column sums).

Let $B$ be a matrix where every entry is non-negative and each row sum and each column sum equals 1, i.e.,
$$\sum_{i=1}^{n}b_{ij}=\sum_{j=1}^{n}b_{ij}=1, b_{ij}\geq 0 $$ ($B$ is a doubly stochastic matrix).

An index set $S\subset[n]\times[n]$ is a permutation set if $S$ has $n$ elements and if for every $(i,j),(i'j')\in S$, $(i,j)\neq(i',j')$ then $i\neq i;$ and $j\neq j'$.

Now suppose there exists a permutation set $S$ such that $a_{ij}\geq 0$ for every $(i,j)\in S$, $a_{ij}\leq 0$ for every $(i,j)\notin S$ and $\sum_{(i,j)\in S} b_{ij}\geq \sum_{(i,j)\in S'} b_{ij}$ for every permuation set $S'$. Is it true that $\langle A,B\rangle_F\geq 0$?

Note this is obviously true if $B$ is a permutation matrix or if $b_{ij}=1/n$ for every $(i,j)$. These seems like the two extreme cases. But how to prove it in general?

## Exact Lean target

Declared as `OMA.S_mo_363072.main` in module `OMAStatements.S_mo_363072`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_363072.lean`; the target is at line 0):

```lean
theorem main :
    ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (hon : ∀ i, 0 ≤ A i (σ i)) (hoff : ∀ i j, j ≠ σ i → A i j ≤ 0)
    (hmax : ∀ τ : Equiv.Perm (Fin n), ∑ i, B i (τ i) ≤ ∑ i, B i (σ i)),
    0 ≤ ∑ i, ∑ j, A i j * B i j
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_363072

theorem OMA.solution : type_of% @OMA.S_mo_363072.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_363072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363072.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_363072` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_363072.main` except through `type_of% @OMA.S_mo_363072.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
