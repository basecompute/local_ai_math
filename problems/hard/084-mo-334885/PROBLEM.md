# Interlacing sequences by polynomials?

- **Difficulty tier:** HARD
- **Problem id:** `mo-334885`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/334885
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Algebraic Geometry, Number Theory

## Statement

Given $t=2^\ell$ where $\ell\in\mathbb N_{>0}$ and $M\in\mathbb Z$ and two sets of integers $\{a_1,\dots,a_t\}$ and $\{b_1,\dots,b_t\}$ with $0<a_1\leq \dots\leq a_t<M$ and $0<b_1\leq \dots\leq b_t<M$ we can find polynomials $f,g\in\mathbb Z[x]$ such that 

$$f(a_i)<g(b_{i})<f(a_{i+1})<g(b_{i+1})$$ holds at every $i\in\{1,\dots,t-1\}$.

 How small will $\max(f_\infty,g_\infty)$ be when $$d_{\max{}}=\max(\mathsf{deg}(f),\mathsf{deg}(g))=O(h(t))$$ where $f_\infty$ and $g_\infty$ refers to largest coefficient by magnitude and $h:\mathbb N_{\geq0}\rightarrow\mathbb N_{\geq0}$ is a strictly increasing function?

I am interested in whether it would be possible that $\max(f_\infty,g_\infty)$ exists at $h(t)=(\log t)^{\alpha}$ at fixed $\alpha\geq0$ and if it exists whether it is bound by $2^{(\log (tM))^\beta}$ at fixed $\beta\geq0$.

 Is there good references?

## Exact Lean target

Declared as `OMA.S_mo_334885.main` in module `OMAStatements.S_mo_334885`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_334885.lean`; the target is at line 0):

```lean
theorem main :
    (∀ (t : ℕ) (M : ℤ), 1 ≤ M → ∀ a b : Fin t → ℤ,
      Monotone a → Monotone b → (∀ i, 0 < a i ∧ a i < M) → (∀ i, 0 < b i ∧ b i < M) →
      ((∃ f g : ℤ[X], interlaces a b f g) ↔ StrictMono a ∧ StrictMono b) ∧
      (StrictMono a → StrictMono b → ∃ f g : ℤ[X], interlaces a b f g ∧
        max f.natDegree g.natDegree ≤ t-1 ∧
        ∀ k, max |f.coeff k| |g.coeff k| ≤ heightBound t M)) ∧
    ∀ ℓ : ℕ, let s := 2^ℓ
      ∃ a b : Fin (4*s) → ℤ, StrictMono a ∧ StrictMono b ∧
        (∀ i, 0 < a i ∧ a i < 6*(s:ℤ)+1) ∧ (∀ i, 0 < b i ∧ b i < 6*(s:ℤ)+1) ∧
        ∀ f g : ℤ[X], interlaces a b f g → 2*s-1 ≤ max f.natDegree g.natDegree
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_334885

theorem OMA.solution : type_of% @OMA.S_mo_334885.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_334885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334885.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_334885` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_334885.main` except through `type_of% @OMA.S_mo_334885.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
