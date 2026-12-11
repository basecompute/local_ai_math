# Derivative of characteristic polynomial of a graph and derivative of characteristic polynomial of a vertex-deleted subgraph have a common root

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-421810`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/421810
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra, Combinatorics

## Statement

Let $G$ be a simple graph and $G-i$ be one of its vertex-deleted subgraphs. Let $\phi(G,x)$ and $\phi(G-i,x)$ be the characteristic polynomials of $G$ and of $G-i$ respectively, with respect to their 0-1 adjacency matrices.

Suppose $\phi^\prime(G,x)$ and $\phi^\prime(G-i,x)$ have a common root $\lambda$. ($f^\prime(x)$ is the derivative of $f(x)$ with respect to $x$.) Does it follow that $\lambda$ is also a root of $\phi(G,x)$? In other words, must $\lambda$ be a multiple eigenvalue of $G$?

## Exact Lean target

Declared as `OMA.S_mo_421810.main` in module `OMAStatements.S_mo_421810`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_421810.lean`; the target is at line 0):

```lean
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (i : Fin (n+1)) (z : ℂ),
    Polynomial.aeval z (adj G).charpoly.derivative = 0 →
    Polynomial.aeval z ((adj G).submatrix i.succAbove i.succAbove).charpoly.derivative = 0 →
    Polynomial.aeval z (adj G).charpoly = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_421810

theorem OMA.solution : type_of% @OMA.S_mo_421810.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_421810

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421810.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_421810` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_421810.main` except through `type_of% @OMA.S_mo_421810.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
