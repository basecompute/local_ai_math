# Amalgamation of commutative subrings

- **Difficulty tier:** MEDIUM
- **Problem id:** `mo-462640`
- **Source:** MathOverflow (research open) — https://mathoverflow.net/questions/462640
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra

## Statement

Let $A$ and $B$ be commutative subrings of a non-commutative ring $X$.

Is there always a commutative ring $Y$ containing $A$ and $B$ preserving their intersection?

This is equivalent to ask if in the pushout square
$\require{AMScd}$
\begin{CD}
A \cap B @>>> A\\
@V V V @VVV\\
B @>>> P
\end{CD}
all the arrows are monomorphsims.

It is some kind of particular case of amalgamation but I could not find any particular reference. I find this a bit unnatural to be true, but I am having a hard time to produce a counterexample.

Maybe it is false in the category of Rings but true in the category of $\mathbb{K}$-algebras over a field by removing the zero divisors in the scalars.

## Exact Lean target

Declared as `OMA.S_mo_462640.main` in module `OMAStatements.S_mo_462640`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_mo_462640.lean`; the target is at line 0):

```lean
theorem main :
    ∀ (A B X : Type u) [CommRing A] [CommRing B] [Ring X]
      (f : A →+* X) (g : B →+* X), Function.Injective f → Function.Injective g →
      ∃ (Y : Type u) (_ : CommRing Y) (i : A →+* Y) (j : B →+* Y),
        Function.Injective i ∧ Function.Injective j ∧
          ∀ a : A, ∀ b : B, i a = j b ↔ f a = g b
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_mo_462640

theorem OMA.solution : type_of% @OMA.S_mo_462640.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_mo_462640

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462640.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_mo_462640` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_mo_462640.main` except through `type_of% @OMA.S_mo_462640.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
