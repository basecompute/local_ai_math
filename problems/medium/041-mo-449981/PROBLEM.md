# Recursion for the number of partitions of $m^n-1$ into powers of $m$

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-449981`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/449981
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory, Combinatorics

## Statement

• Let $a(n,m)$ be the number of partitions of $m^n-1$ into powers of $m$. In other words,
$$a(n,m)=[z^{m^n-1}] \prod\limits_{k\geqslant 0} \frac{1}{1-z^{m^k}}$$

• Let
$$
R(n,m,q)=\sum\limits_{j=0}^{m(q+1)-1}R(n-1,m,j),\\
R(0,m,q)=1
$$

I conjecture that $$R(n,m,0)=a(n+1,m)$$

Here is the PARI/GP prog to check it numerically:

 [code] 
Is there a way to prove it?

## Exact Lean target

Declared as `OMA.S_mo_449981.main` in module `OMAStatements.S_mo_449981`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_449981.lean`; the target is at line 0):

```lean
theorem main : ∀ (m n : ℕ), 1 ≤ m →
    R m n 0 = coeff (m^(n+1)-1) (series m n)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_449981

theorem OMA.solution : type_of% @OMA.S_mo_449981.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_449981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449981.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_449981` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_449981.main` except through `type_of% @OMA.S_mo_449981.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
