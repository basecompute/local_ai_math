# Divisibility of the derivatives of a polynomial

- **Difficulty tier:** HARD
- **Problem id:** `mo-335694`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/335694
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Uncategorised

## Statement

(Related to MO Problem 9924.)

Suppose that $f$ is a polynomial of degree $d>0$ over a field of zero characteristic.

It is not difficult to see that if $Q$ is yet another, non-constant polynomial, such that the formal derivatives $(Qf)^{(k)}$ are divisible by $f$ for all $1\le k\le\deg Q$, then $f(x)=Cx^d$, up to a linear change of the variable. Notice also that $(Qf)^{(k)}$ cannot be divisible by $f$ for $k=\deg Q+1$.

Since there are no polynomials $f$ other than $f(x)=Cx^d$ such that $(Qf)^{(k)}$ are divisible by $f$, we relax the divisibility requirement, as follows. Suppose we are given a polynomial $f$ of degree $d>0$ and an integer $2\le m\le d/2$, and we want to find a non-constant polynomial $Q$ such that

 $$ (Qf)^{(k)} = P_kf+R_k,\quad 1\le k\le\deg Q \tag{$\ast$} $$
with $\deg R_k<m$; that is, the derivatives $(Qf)^{(k)}$ are divisible by $f$ up to terms of degree smaller than $m$, for all $1\le k\le\deg Q$.

As an example, consider the polynomial $f(x)=x^d+r(x)$, where $e:=\deg r<m$. Letting $Q(x):=x^q$ with $q\le m-e$, for each $k\in[1,q]$ we have
 $$ (Qf)^{(k)} = C x^{q-k} f(x) - C x^{q-k}r(x) + (x^qr(x))^{(k)} = C x^{q-k} f(x) + R_k, $$
where $\deg R_k\le …

## Exact Lean target

Declared as `OMA.S_mo_335694.main` in module `OMAStatements.S_mo_335694`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_335694.lean`; the target is at line 0):

```lean
theorem main : ∀ (f : K[X]) (m : ℕ), 2 ≤ m → 2*m ≤ f.natDegree →
    ((∃ Q : K[X], 0 < Q.natDegree ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q*f) = P*f+R ∧ R.natDegree < m) ↔
    ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X - C a) ^ f.natDegree + r)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_335694

theorem OMA.solution : type_of% @OMA.S_mo_335694.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_335694

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335694.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_335694` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_335694.main` except through `type_of% @OMA.S_mo_335694.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
