import Universal.Core

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

theorem principal_primitive (m : ℕ) [NeZero m] : IsPrimitiveRoot (principal m) m :=
  Complex.isPrimitiveRoot_exp m (NeZero.ne _)

def cyc (m : ℕ) [NeZero m] : RingAut ℂ →* (ZMod m)ˣ :=
  modularCyclotomicCharacter ℂ (principal_primitive m).card_rootsOfUnity

lemma cyc_spec {m : ℕ} [NeZero m] (σ : RingAut ℂ) {z : ℂ} (h : z^m = 1) :
    σ z = z ^ (cyc m σ).val.val := by
  have hz : z ≠ 0 := fun h0 => by rw [h0,zero_pow (NeZero.ne m)] at h; exact zero_ne_one h
  exact modularCyclotomicCharacter.spec ℂ (principal_primitive m).card_rootsOfUnity σ
    (t := Units.mk0 z hz) ((mem_rootsOfUnity' m _).mpr h)

/-- Read the character from one frequency. This is the coefficient action, not
an automorphism applied to the analytic logarithm. -/
def phaseOf {m : ℕ} [NeZero m] (r : (ZMod m)ˣ → ℂ) (σ : RingAut ℂ) : ℂ :=
  σ (Hilbert12.Circular.R r (cyc m σ)⁻¹.val) / Hilbert12.Circular.R r 1

def eps (σ : RingAut ℂ) := σ I / I

variable {k : ℕ}

def Block.phase (p : Block k) (X : ℂ) := phaseOf (p.root X 1)

abbrev Letter (k : ℕ) := Σ p : Block k, ZMod p.m
abbrev Word (k : ℕ) := Fin 2 × (Fin k → Letter k)

def mode (X : ℂ) (u : Word k) (σ : RingAut ℂ) :=
  eps σ ^ u.1.val * ∏ j, (u.2 j).1.phase X σ ^ (u.2 j).2.val

def weight (X : ℂ) (u : Word k) : ℂ :=
  I ^ u.1.val * ∏ j, ((u.2 j).1.R X 1 (u.2 j).2 /
    ((u.2 j).1.m : ℂ) / (Fintype.card (Block k) : ℂ))

def l (z : ℂ) : ℝ := z.re + z.im

def Occurs {K : Type} [Field K] [Algebra K ℂ] (x : K) (k : ℕ) (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∃ u : Word k, ∀ σ : Gal(ℂ/K), χ σ = mode (algebraMap K ℂ x) u σ.toRingEquiv

def lifted (K : Type) [Field K] [Algebra K ℂ] : Gal(ℂ/K) →* RingAut ℂ where
  toFun := AlgEquiv.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A real conjugation represented on ℂ via a change of embedding of the base. -/
def realAction (K : Type) [Field K] [Algebra K ℂ] (v : K →+* ℝ) (σ : Gal(ℂ/K)) : Prop :=
  ∃ t : RingAut ℂ, (∀ a, t (algebraMap K ℂ a) = v a) ∧
    ∀ z, t (σ z) = starRingEnd ℂ (t z)

def EvenAtSmall {K : Type} [Field K] [Algebra K ℂ] (x : K) (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∀ (v w : K →+* ℝ), |v x| ≤ 1 → |w x| ≤ 1 → ∀ σ τ : Gal(ℂ/K),
    realAction K v σ → realAction K w τ → χ σ = χ τ

end TorsionFields
