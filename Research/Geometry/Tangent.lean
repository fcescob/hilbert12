import Research.Geometry.Weights
import Research.Geometry.StalkFiniteLoop
import Mathlib.Algebra.DualNumber

/-! A tangent vector is a map out of the dual numbers, not a chosen matrix.
The eigenvalue condition is equality of these maps on the integral model. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory IsLocalRing TrivSqZeroExt ReturnComparison
open scoped Classical

namespace Dual
variable {D E F : Type} [Field D] [Field E] [Field F]

abbrev base (D : Type) [Field D] : D →+* DualNumber D := (inlAlgHom D D D).toRingHom
abbrev reduce (D : Type) [Field D] : DualNumber D →+* D := (fstHom D D D).toRingHom

scoped instance dualLocalRing : IsLocalRing (DualNumber D) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [isUnit_iff_isUnit_fst,isUnit_iff_isUnit_fst,fst_sub,fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

scoped instance reduce_local : IsLocalHom (reduce D) :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

@[simp] lemma reduce_base : (reduce D).comp (base D) = RingHom.id _ := rfl

/-- Extend coefficients and multiply the infinitesimal coordinate by `c`. -/
def change (e : D →+* E) (c : E) : DualNumber D →+* DualNumber E where
  toFun x := inl (e x.fst) + inr (c * e x.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [DualNumber.snd_mul,fst_add,snd_add,fst_inl,fst_inr,snd_inl,snd_inr,
        map_add,map_mul]
      ring

@[simp] lemma change_fst (e : D →+* E) (c : E) (a : DualNumber D) :
    (change e c a).fst = e a.fst := by simp [change]

@[simp] lemma change_snd (e : D →+* E) (c : E) (a : DualNumber D) :
    (change e c a).snd = c * e a.snd := by simp [change]

lemma change_comp (e : D →+* E) (f : E →+* F) (c : E) (d : F) :
    (change f d).comp (change e c) = change (f.comp e) (d*f c) := by
  ext a <;> simp [mul_assoc]

lemma change_id (D : Type) [Field D] : change (RingHom.id D) 1 = RingHom.id _ := by
  ext a <;> simp

lemma change_reduce (e : D →+* E) (c : E) :
    (reduce E).comp (change e c) = e.comp (reduce D) := RingHom.ext fun _ => change_fst _ _ _

lemma change_base (e : D →+* E) (c : E) :
    (change e c).comp (base D) = (base E).comp e := by ext a <;> simp [base]

lemma change_injective (e : D →+* E) {c : E} (hc : c ≠ 0) :
    Function.Injective (change e c) := by
  intro a b h
  have hf := congrArg TrivSqZeroExt.fst h
  have hs := congrArg TrivSqZeroExt.snd h
  rw [change_fst,change_fst] at hf
  rw [change_snd,change_snd] at hs
  exact TrivSqZeroExt.ext (e.injective hf) (e.injective (mul_left_cancel₀ hc hs))

end Dual

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]

namespace Model
variable (Y : Model K)

structure Vector (P : Y.Pt D) where
  map : Spec (CommRingCat.of (DualNumber D)) ⟶ Y.X
  atPoint : sp (Dual.reduce D) ≫ map = P.val
  «over» : map ≫ Y.π = sp (Dual.base D) ≫ genericMap K D

namespace Vector
variable {Y} {P : Y.Pt D} (V : Y.Vector P)

def Nonzero : Prop := V.map ≠ sp (Dual.base D) ≫ P.val

def Eigen (χ : IdealCharacter K D) : Prop := ∀ a ∈ χ.domain,
  V.map ≫ Y.ψ a = sp (Dual.change (RingHom.id D) (χ.value a).val) ≫ V.map

lemma Eigen.fixes {χ : IdealCharacter K D} (h : V.Eigen χ) (a : Id K) (ha : a ∈ χ.domain) :
    Y.act a P = P := by
  apply Subtype.ext
  change P.val ≫ Y.ψ a = P.val
  rw [← V.atPoint,Category.assoc,h a ha,← Category.assoc,← sp_comp,Dual.change_reduce]

end Vector
end Model
#print axioms Model.Vector.Eigen.fixes
end TorsionFields.Geometry
