import Research.Geometry.OrdinaryAffineLift
import Research.Geometry.OrdinaryAffinePointBase
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Two affine opens for a Frobenius lift, its divided differential, and a
finite residue-field point where that differential is invertible. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}

/-- `t` lives on the target chart, whereas both the restricted coordinates
and the Frobenius errors are functions on the source chart `W`. -/
structure OrdinaryAffineData (π : X ⟶ Spec (.of ℤ_[p])) (f : X ⟶ X) where
  V : X.Opens
  W : X.Opens
  hV : IsAffineOpen V
  hW : IsAffineOpen W
  le : W ≤ V
  maps : W ≤ f ⁻¹ᵁ V
  n : ℕ
  t : Fin n → Γ(X,V)
  g : Fin n → Γ(X,W)
  formula : ∀ i, (f.appLE V W maps).hom (t i) =
    ((X.presheaf.map (homOfLE le).op).hom (t i)) ^ p + p * g i
  b : letI := (Spec.preimage (hW.fromSpec ≫ π)).hom.toAlgebra
      Module.Basis (Fin n) Γ(X,W) Ω[Γ(X,W)⁄ℤ_[p]]
  hb : letI := (Spec.preimage (hW.fromSpec ≫ π)).hom.toAlgebra
       ∀ i, b i = KaehlerDifferential.D ℤ_[p] Γ(X,W) ((X.presheaf.map (homOfLE le).op).hom (t i))
  etale : letI := (Spec.preimage (hW.fromSpec ≫ π)).hom.toAlgebra
          (MvPolynomial.aeval (R := ℤ_[p]) (fun i ↦
            (X.presheaf.map (homOfLE le).op).hom (t i))).toRingHom.FormallyEtale
  k : Type
  [field : Field k]
  [finite : Finite k]
  [char : CharP k p]
  e : Γ(X,W) →+* k
  coeff : e.comp (Spec.preimage (hW.fromSpec ≫ π)).hom =
    (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod
  nonvanishing : letI := (Spec.preimage (hW.fromSpec ≫ π)).hom.toAlgebra
                 e (ordinaryAffineMatrix (p := p) (fun i ↦
                   (X.presheaf.map (homOfLE le).op).hom (t i)) g b).det ≠ 0

attribute [instance] OrdinaryAffineData.field OrdinaryAffineData.finite OrdinaryAffineData.char

namespace OrdinaryAffineData
variable {π : X ⟶ Spec (.of ℤ_[p])} {f : X ⟶ X} (C : OrdinaryAffineData π f)

/-- The restricted coordinates on the source. -/
abbrev s (i : Fin C.n) : Γ(X,C.W) := (X.presheaf.map (homOfLE C.le).op).hom (C.t i)

/-- In the frame of the restricted coordinates, the actual pullback
differential has matrix `p` times the divided matrix. -/
theorem differential (i j : Fin C.n) :
    letI := (Spec.preimage (C.hW.fromSpec ≫ π)).hom.toAlgebra
    C.b.repr (KaehlerDifferential.D ℤ_[p] Γ(X,C.W) ((f.appLE _ _ C.maps).hom (C.t i))) j =
      (p : Γ(X,C.W)) * ordinaryAffineMatrix (p := p) C.s C.g C.b i j := by
  let := (Spec.preimage (C.hW.fromSpec ≫ π)).hom.toAlgebra
  rw [C.formula, map_add, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul Γ(X,C.W),
    Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, ← C.hb i, ← smul_add,
    map_smul, map_add, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply, ordinaryAffineMatrix,
    Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]

/-- The ordinary point as an actual field-valued point of the scheme. -/
def point : Spec (.of C.k) ⟶ X := sp C.e ≫ C.hW.fromSpec

theorem point_over : C.point ≫ π = sp (ZMod.castHom (dvd_refl p) C.k) ≫ sp PadicInt.toZMod := by
  have h : sp (Spec.preimage (C.hW.fromSpec ≫ π)).hom = C.hW.fromSpec ≫ π := Spec.map_preimage _
  rw [point, Category.assoc, ← h, ← sp_comp, C.coeff, sp_comp]

theorem point_mem : C.point (closedPoint C.k) ∈ C.W :=
  C.hW.range_fromSpec.le (Set.mem_range_self (sp C.e (closedPoint C.k)))

#print axioms differential
#print axioms point_over
#print axioms point_mem
end OrdinaryAffineData
end TorsionFields.Geometry.Disk
