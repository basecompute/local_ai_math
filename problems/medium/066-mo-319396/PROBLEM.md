# Are there any conditions on the moments that make a measure a probability measure?

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-319396`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/319396
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Probability

## Statement

For a positive Borel measure $\mu$ on the real line interval $[-1, 1]$, let $\displaystyle{m_n = \int_{-\infty}^\infty x^n d\mu(x)}$, i.e. the $n$th moments of the measure. Are there any conditions on $m_n$, $n \ge 1$, for when $\mu$ can be made into a probability measure, i.e. $\mu(\mathbb{R}) < \infty$? Recall that the moments of a uniform distribution on $[-1,1]$ are $1/(n+1)$ for even $n$. The measure given by density $p(x)= 1/(2|x|)$ for $x \in [-1,1]$ has moments $1/n$ for even $n$. So it seems that two moment sequences with very similar asymptotic behavior can give different answers to this question.

Edit:
Actually, consider the additional example of the densities $1/(4\sqrt{x})$ and $1/4(1/x-1/\sqrt{x})$ in $[-1,1]$ which have even moments $1/(2n+1)$ and $1/(2n(2n+1))$ respectively. So some sort of upper bound condition on the moments is certainly out of the question. In fact, are there two measures $\mu$ with and $\nu$ that both have the moment sequence $m_1,m_2,...$ where one is finite and the other is infinite?

## Exact Lean target

Declared as `OMA.S_mo_319396.main` in module `OMAStatements.S_mo_319396`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_319396.lean`; the target is at line 0):

```lean
theorem main :
    (∀ μ : Measure I, (∀ n : ℕ, 0<n → Integrable (fun x:I => x.val^n) μ) →
      μ univ = μ {origin} + ∑' j : ℕ, ENNReal.ofReal (term (moment μ) j)) ∧
    (∃ μ ν : Measure I, μ univ = 1 ∧ ν univ = ⊤ ∧ ∀ n : ℕ, 0<n →
      Integrable (fun x : I => x.val^n) μ ∧ Integrable (fun x : I => x.val^n) ν ∧
      moment μ n = moment ν n)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_319396

theorem OMA.solution : type_of% @OMA.S_mo_319396.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_319396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319396.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_319396` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_319396.main` except through `type_of% @OMA.S_mo_319396.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
