# 056 · Amalgamation of commutative subrings

- **Problem id:** `mo-462640` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/462640
- **lefttosolve.com:** https://lefttosolve.com/p/mo-462640 (open at launch; first solved there 2026-11-28; reference proof 54 lines)
- **Exactly what the model saw:** [`problems/medium/056-mo-462640/`](../../../problems/medium/056-mo-462640/)
- **Budget per attempt:** 200,000 output tokens, 60 min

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

## Lean target

`OMA.S_mo_462640.main` in `OMAStatements.S_mo_462640`:

```lean
theorem main :
    ∀ (A B X : Type u) [CommRing A] [CommRing B] [Ring X]
      (f : A →+* X) (g : B →+* X), Function.Injective f → Function.Injective g →
      ∃ (Y : Type u) (_ : CommRing Y) (i : A →+* Y) (j : B →+* Y),
        Function.Injective i ∧ Function.Injective j ∧
          ∀ a : A, ∀ b : B, i a = j b ↔ f a = g b
```

## Outcome

**Solved** on attempt 1 of 3 (118,324 output tokens, proof).

Totals over all attempts: 1 attempt(s), 118,324 output tokens, 6,826,128 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 118,324 | 186,716 | 6,826,128 | 77 | 77 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_462640
import Mathlib

universe u

noncomputable section

namespace OMA.Aux

/-- The fibre product `A ×_X B`, as a subring of the product `A × B`: the pairs having the same
image in the ambient ring. -/
def pb {A B X : Type u} [CommRing A] [CommRing B] [Ring X] (f : A →+* X) (g : B →+* X) :
    Subring (A × B) :=
  (f.comp (RingHom.fst A B)).eqLocus (g.comp (RingHom.snd A B))

end OMA.Aux

namespace OMA
namespace Amalgam

variable {A B X : Type u} [CommRing A] [CommRing B] [Ring X] {f : A →+* X} {g : B →+* X}

/-- The strong amalgam of two commutative subrings of an arbitrary associative ring exists: it is
the pushout `A ⊗_D B` in commutative rings, where `D = A ×_X B` is the fibre product.  The additive
map `A ⊗_D B → X` given on simple tensors by `a ⊗ b ↦ f a * g b` is well defined (elements of `D`
map to elements lying in both commutative subrings `f A` and `g B`, hence commuting with both), and
it detects the images of `A` and of `B`, which gives injectivity and the cross-equality condition. -/
theorem exists_strong_amalgam (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (Y : Type u) (_ : CommRing Y) (i : A →+* Y) (j : B →+* Y),
      Function.Injective i ∧ Function.Injective j ∧
        ∀ a : A, ∀ b : B, i a = j b ↔ f a = g b := by
  -- the fibre product over `X`
  let S : Subring (A × B) := OMA.Aux.pb f g
  let D : Type u := S
  haveI : CommRing D := inferInstance
  let p : D →+* A := (RingHom.fst A B).comp (Subring.subtype S)
  let q : D →+* B := (RingHom.snd A B).comp (Subring.subtype S)
  have hpq : ∀ d : D, f (p d) = g (q d) := fun d => show f (p d) = g (q d) from d.2
  have memD : ∀ (a : A) (b : B), f a = g b → ∃ (d : D), p d = a ∧ q d = b := by
    intro a b hab
    exact ⟨⟨(a, b), hab⟩, rfl, rfl⟩
  letI : Algebra D A := p.toAlgebra
  letI : Algebra D B := q.toAlgebra
  -- the biadditive pairing `(a, b) ↦ f a * g b`
  let φ : A →+ B →+ X :=
    { toFun := fun a =>
        { toFun := fun b => f a * g b
          map_zero' := by show f a * g 0 = 0; rw [map_zero, mul_zero]
          map_add' := fun b₁ b₂ => by rw [map_add, mul_add] }
      map_zero' := by
        ext b
        show f 0 * g b = 0
        rw [map_zero, zero_mul]
      map_add' := fun a₁ a₂ => by
        ext b
        show f (a₁ + a₂) * g b = f a₁ * g b + f a₂ * g b
        rw [map_add, add_mul] }
  -- elements of `D` act inside the commutative subring `f '' A`
  have commFA : ∀ (d : D) (a : A), f (p d) * f a = f a * f (p d) := by
    intro d a
    rw [← map_mul f, mul_comm, map_mul]
  -- ... and likewise inside `g '' B`, so the pairing is `D`-balanced
  have φ_bal : ∀ (d : D) (a : A) (b : B), φ (d • a) b = φ a (d • b) := by
    intro d a b
    show f (p d * a) * g b = f a * g (q d * b)
    calc f (p d * a) * g b = (f (p d) * f a) * g b := by rw [map_mul]
      _ = (f a * f (p d)) * g b := by rw [commFA d a]
      _ = f a * (f (p d) * g b) := by rw [mul_assoc]
      _ = f a * (g (q d) * g b) := by rw [hpq d]
      _ = f a * g (q d * b) := by rw [map_mul]
  let m : TensorProduct D A B →+ X := TensorProduct.liftAddHom φ φ_bal
  have m_tmul : ∀ (a : A) (b : B), m (a ⊗ₜ b) = f a * g b := fun _ _ => rfl
  let i : A →+* TensorProduct D A B := Algebra.TensorProduct.includeLeftRingHom (R := D)
  let j : B →+* TensorProduct D A B := (Algebra.TensorProduct.includeRight (R := D)).toRingHom
  have mi : ∀ a : A, m (i a) = f a := by
    intro a
    show m (a ⊗ₜ (1 : B)) = f a
    rw [m_tmul, map_one, mul_one]
  have mj : ∀ b : B, m (j b) = g b := by
    intro b
    show m ((1 : A) ⊗ₜ b) = g b
    rw [m_tmul, map_one, one_mul]
  have cij : ∀ d : D, i (p d) = j (q d) := by
    intro d
    show (p d) ⊗ₜ (1 : B) = (1 : A) ⊗ₜ (q d)
    have h1 : (p d : A) = d • (1 : A) := by
      show (p d : A) = algebraMap D A d * (1 : A)
      rw [mul_one]
      exact rfl
    have h2 : (q d : B) = d • (1 : B) := by
      show (q d : B) = algebraMap D B d * (1 : B)
      rw [mul_one]
      exact rfl
    rw [h1, h2]
    exact TensorProduct.smul_tmul d (1 : A) (1 : B)
  refine ⟨TensorProduct D A B, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact i
  · exact j
  · intro a b hab
    exact hf (((mi a).symm.trans (congrArg m hab)).trans (mi b))
  · intro a b hab
    exact hg (((mj a).symm.trans (congrArg m hab)).trans (mj b))
  · intro a b
    constructor
    · intro h
      exact ((mi a).symm.trans (congrArg m h)).trans (mj b)
    · intro h
      obtain ⟨d, h1, h2⟩ := memD a b h
      rw [← h1, ← h2, cij d]

end Amalgam

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_462640.main := by
  intros A B X hA hB instX f g hf hg
  exact OMA.Amalgam.exists_strong_amalgam hf hg
```
