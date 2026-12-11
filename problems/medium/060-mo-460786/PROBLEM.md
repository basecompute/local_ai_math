# $R$-recursion for the A235129

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-460786`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/460786
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory, Combinatorics

## Statement

• Let $a(n)$ be A235129 i.e. an integer sequence such that its exponential generating function $A(x)$ satisfies
$$
A'(x) = 1 + A(x)\exp(A(x))
$$
The sequence begins with
$$
1, 1, 3, 12, 64, 424, 3358, 30952, 325488, 3845724, 50437624, 727094704, 11427436072, 194468970904
$$

• Also, $a(n)$ is the number of increasing trees on vertex set $[n]$ in which vertices of out-degree $r$ come in $r$ varieties for $r\geqslant 1$ or, more picturesquely, each non-leaf vertex has a favorite child.

• Let
$$
R(n, q) = R(n-1, q+1) + (q+1)\sum\limits_{j=0}^{q}\binom{q}{j}R(n-1, j), \\
R(0, q) = [q = 0]
$$
Here square bracket denotes Iverson bracket.

I conjecture that $$R(n-1,0)=a(n).$$

Here is the PARI/GP program to check it numerically:

 [code] 
Is there a way to prove it?

## Exact Lean target

Declared as `OMA.S_mo_460786.main` in module `OMAStatements.S_mo_460786`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_460786.lean`; the target is at line 0):

```lean
theorem main :
    ∀ A : PowerSeries ℚ, A.constantCoeff = 0 → PowerSeries.derivative (R := ℚ) A = rhs.subst A →
      ∀ n : ℕ, (R n 0 : ℚ) = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) A
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_460786

theorem OMA.solution : type_of% @OMA.S_mo_460786.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_460786

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460786.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_460786` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_460786.main` except through `type_of% @OMA.S_mo_460786.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
