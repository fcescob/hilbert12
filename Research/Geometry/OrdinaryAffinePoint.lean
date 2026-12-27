import Research.Geometry.OrdinaryAffinePointGeneric
import Mathlib.RingTheory.Jacobson.Ring

/-! Ordinary closed points exist on a nonempty smooth special chart. -/

namespace TorsionFields.Geometry.Disk
open KaehlerDifferential

variable {p : ℕ} [hprime : Fact p.Prime] {A J : Type} [CommRing A] [Algebra ℤ_[p] A]

/-- A function which survives at a special prime survives at a finite field point
of the closure of that prime. -/
theorem exists_finiteFieldPoint_of_notMem [Algebra.FiniteType ℤ_[p] A]
    (q : Ideal A) [q.IsPrime] (hq : (p : A) ∈ q) (x : A) (hx : x ∉ q) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (e : A →+* k),
      q ≤ RingHom.ker e ∧ e x ≠ 0 := by
  let S := A ⧸ q
  have : CharP S p := by
    rw [CharP.charP_iff_prime_eq_zero hprime.out, ← map_natCast (Ideal.Quotient.mk q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  let _ := (PadicInt.toZMod (p := p)).toAlgebra
  let _ := (ZMod.castHom (dvd_refl p) S).toAlgebra
  have : IsScalarTower ℤ_[p] (ZMod p) S :=
    IsScalarTower.of_algebraMap_eq' (padicInt_eq_toZMod _)
  have : Algebra.FiniteType (ZMod p) S := .of_restrictScalars_finiteType ℤ_[p] _ _
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ZMod p)
  have hm : ∃ m : Ideal S, m.IsMaximal ∧ Ideal.Quotient.mk q x ∉ m := by
    by_contra! h
    apply hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot]
    have he : (⊥ : Ideal S).jacobson = ⊥ := by
      rw [← Ideal.radical_eq_jacobson, (inferInstance : (⊥ : Ideal S).IsPrime).radical]
    rw [← he, Ideal.jacobson, Ideal.mem_sInf]
    exact fun m hm => h m hm.2
  obtain ⟨m, hm, hx'⟩ := hm
  let k := S ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  have : Module.Finite (ZMod p) k := finite_of_finite_type_of_isJacobsonRing _ _
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  refine ⟨k, inferInstance, Module.finite_of_finite (ZMod p), inferInstance,
    (Ideal.Quotient.mk m).comp (Ideal.Quotient.mk q), ?_, ?_⟩
  · intro y hy
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
  · exact fun hz => hx' (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- A smooth affine chart with a differential coordinate frame and nonempty
special fibre has an ordinary point over a finite extension of the prime field. -/
theorem exists_ordinaryAffinePoint [Fintype J] [DecidableEq J] [Algebra.Smooth ℤ_[p] A]
    (hp : ¬ IsUnit (p : A)) (t g : J → A) (b : Module.Basis J A Ω[A⁄ℤ_[p]])
    (hb : ∀ i, b i = D ℤ_[p] A (t i)) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (e : A →+* k),
      e (ordinaryAffineMatrix (p := p) t g b).det ≠ 0 := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal (Ideal.span {(p : A)})
    (mt Ideal.span_singleton_eq_top.mp hp)
  obtain ⟨q, _, hq, hpq, hx⟩ := exists_ordinaryAffinePrime m
    (hpm (Ideal.subset_span (Set.mem_singleton _))) t g b hb
  obtain ⟨k, hk, hfin, hchar, e, _, he⟩ := exists_finiteFieldPoint_of_notMem q hpq _ hx
  exact ⟨k, hk, hfin, hchar, e, he⟩

#print axioms exists_finiteFieldPoint_of_notMem
#print axioms exists_ordinaryAffinePoint

end TorsionFields.Geometry.Disk
