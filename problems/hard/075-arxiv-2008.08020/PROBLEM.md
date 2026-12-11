# V Tree -- Continued Fraction Expansion, Stern-Brocot Tree, Minkowski's $?(x)$ Function In Binary: Exponentially Faster

- **Difficulty tier:** HARD
- **Problem id:** `arxiv-2008.08020`
- **Source:** arXiv abstracts (research open) — https://arxiv.org/abs/2008.08020
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

We also define the binary version of Minkowski's question mark function, $?_V$, and conjecture that it has no derivative at rational points (for the original, $?'(x)=0, x\in Q$).

The Stern-Brocot tree and Minkowki's question mark function $?(x)$ (or Conway's box function) are related to the continued fraction expansion of numbers from Q with unary encoding of the partial denominators. We first define binary encodings $C_I, C_{II}$ of the natural numbers, adapted to the Gauß-Kuz'min measure for the distribution of partial denominators. We then define the V$_1$ tree as analogue to the Stern-Brocot tree, using the binary encondings $C_I, C_{II}$. We shall see that all numbers with denominator $q$ are present in the first $3.44\log_2(q)$ levels, instead of $1/q$ appearing in level $q$ in the Stern-Brocot tree. The extension of the V$_1$ tree, the V tree, covers all numbers from Q exactly once. We also define the binary version of Minkowski's question mark function, $?_V$, and conjecture that it has no derivative at rational points (for the original, $?'(x)=0, x\in Q$).

## Exact Lean target

Declared as `OMA.S_arxiv_2008_08020.main` in module `OMAStatements.S_arxiv_2008_08020`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_arxiv_2008_08020.lean`; the target is at line 0):

```lean
theorem main : ∀ F : ℝ → ℝ, Encodes F → ∀ p q : ℕ, 0 < p → p < q →
    ¬ DifferentiableAt ℝ F ((p:ℝ)/q)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_arxiv_2008_08020

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08020.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_arxiv_2008_08020

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2008_08020.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_arxiv_2008_08020` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_arxiv_2008_08020.main` except through `type_of% @OMA.S_arxiv_2008_08020.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
