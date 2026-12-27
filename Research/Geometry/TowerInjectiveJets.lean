import Research.Geometry.TowerInjective
import Research.Geometry.ChartTangentPoint
import Research.Geometry.TowerSupport

/-! Return powers at a fixed split chart. A finite list of inverse points
suffices to force an invertible linear part, even before diagonalization. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IsLocalRing Disk Filter Rigidity.Chart Rigidity.InverseSpectrum
open scoped Classical Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D} {v : Place K}

/-- Every neighborhood in the tower filter on return ideals contains a
positive power of each prime outside a finite set. The center is added to
the test list before choosing a common exponent. -/
theorem eventually_prime_pow_of_towerFilter [Algebra K ℂ] [IsProper Y.π] (i : D →ₐ[K] ℂ)
    (ho : Y.FiniteOrbit (Y.change i P)) {W : Y.returnSubmonoid P → Prop}
    (h : ∀ᶠ b in Y.towerFilter (Y.change i P) v (Y.returnSubmonoid P), W b) :
    ∀ᶠ w in cofinite, ∃ n : ℕ, 0 < n ∧ ∃ hn : Y.act (primeId w ^ n) P = P,
      W ⟨primeId w ^ n,hn⟩ := by
  obtain ⟨t,ht,hW⟩ := h
  let s := insert (Y.change i P) t
  have hs : ↑s ⊆ Y.tower (Y.change i P) v := by
    rw [show s = _ from rfl,Finset.coe_insert]
    exact Set.insert_subset (Y.tower_root _ _) ht
  have hr : ∀ᶠ w in cofinite, ∀ Q : ↥s, Y.Returns Q.val w := by
    apply eventually_all.mpr
    intro Q
    have hQ := Y.finiteOrbit_of_tower ho (hs Q.property)
    exact (Y.finiteOrbit_action _ (Y.defined_of_finiteOrbit hQ) hQ).2
  filter_upwards [hr] with w hw
  choose n hn hfix using hw
  let e := ∏ Q : ↥s, n Q
  have he (Q : Y.Pt ℂ) (hQ : Q ∈ s) : Y.act (primeId w ^ e) Q = Q := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ (⟨Q,hQ⟩ : ↥s))
    rw [show e = _ from hk,pow_mul]
    exact (Y.returnSubmonoid Q).pow_mem (hfix ⟨Q,hQ⟩) k
  have hp : Y.act (primeId w ^ e) P = P := by
    apply Y.change_injective i
    rw [Y.change_act]
    exact he _ (Finset.mem_insert_self _ _)
  exact ⟨e,Finset.prod_pos fun Q _ => hn Q,hp,
    hW ⟨_,hp⟩ fun Q hQ => he Q (Finset.mem_insert_of_mem hQ)⟩

namespace SplitChart
variable {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {J : Type} [Fintype J] [DecidableEq J]
  (C : Y.SplitChart P ι v J)
local notation "κ" => (PadicInt.Coe.ringHom (p := p))

/-- Test the coordinate vectors on actual germs with unimodular first jets.
Only order two at one sufficiently high precision is used for each column. -/
theorem eventually_jacobian_residue_of_jets {l : Filter (Y.returnSubmonoid P)}
    (hj : JetsTendstoId (sectionPrime C.z C.y rfl) l
      (fun b => loop (Y.baseEnd C.g b.val) C.y (C.closed_fixed b))) :
    ∀ᶠ b in l, (jacobian (C.series b)).map (residue ℤ_[p]) = 1 := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  let : Algebra ℤ_[p] C.Germ := (stalkBase C.π C.y).toAlgebra
  obtain ⟨r,hr⟩ := C.exists_unimodular_germs
  let A := jacobian fun i => C.taylor (r i)
  have hcol : ∀ᶠ b in l, ∀ j i : J,
      residue ℤ_[p] ((A * jacobian (C.series b)) i j) = residue ℤ_[p] (A i j) := by
    apply eventually_all.mpr
    intro j
    let x : J → ℚ_[p] := Pi.single j 1
    obtain ⟨k,hk⟩ := dual_jet_precision (sectionEval C.z C.y rfl)
      (z := sectionPrime C.z C.y rfl) rfl (C.jetEval x) (C.jetEval_reduce x)
      (RingHom.ext (sectionEval_stalkBase C.section_eq rfl)) (C.jetEval_base x) 1
      (show (p : ℤ_[p]) ≠ 0 from PadicInt.prime_p.ne_zero)
    filter_upwards [hj 2 k] with b hb
    intro i
    obtain ⟨y,hy⟩ := hk _ (hb (r i))
    rw [one_mul,map_sub,TrivSqZeroExt.snd_sub,← RingHom.comp_apply,C.jetEval_action] at hy
    change (A.map κ *ᵥ (jacobian (C.series b)).map κ *ᵥ Pi.single j 1) i -
      (A.map κ *ᵥ Pi.single j 1) i = _ at hy
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul,Matrix.mulVec_single_one,Matrix.mulVec_single_one,
      Matrix.col_apply,Matrix.col_apply] at hy
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    refine ⟨y,IsFractionRing.injective ℤ_[p] ℚ_[p] ?_⟩
    rw [map_sub,map_mul]
    exact hy
  filter_upwards [hcol] with b hb
  have hu : IsUnit (A.map (residue ℤ_[p])) := hr.map (residue ℤ_[p]).mapMatrix
  apply hu.mul_left_cancel
  rw [mul_one,← Matrix.map_mul]
  exact Matrix.ext fun i j => hb j i

variable [Algebra K ℂ] [IsProper Y.π] (i : D →ₐ[K] ℂ)
  (hj : JetsTendstoId (sectionPrime C.z C.y rfl)
    (Y.towerFilter (Y.change i P) v (Y.returnSubmonoid P))
    (fun b => loop (Y.baseEnd C.g b.val) C.y (C.closed_fixed b)))
include hj

/-- Here the chart and its residue characteristic are fixed; the varying
prime is the one whose positive power is to act by a disk automorphism. -/
theorem eventually_isUnit_jacobian_of_jets :
    ∀ᶠ w in cofinite, ∃ n : ℕ, 0 < n ∧ ∃ hn : Y.act (primeId w ^ n) P = P,
      IsUnit (jacobian (C.series ⟨primeId w ^ n,hn⟩)) := by
  have ho : Y.FiniteOrbit (Y.change i P) := (Y.finite_orbit_change i P).mpr C.finite_range_act
  apply eventually_prime_pow_of_towerFilter (v := v) i ho
    (W := fun b => IsUnit (jacobian (C.series b)))
  filter_upwards [C.eventually_jacobian_residue_of_jets hj] with b hb
  rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,
    RingHom.mapMatrix_apply,hb,Matrix.det_one]
  exact one_ne_zero

variable [Algebra.IsAlgebraic K D]

theorem eventually_injOn_tower_of_jets :
    ∀ᶠ w in cofinite, ∃ e : ℕ, 0 < e ∧ Y.act (primeId w ^ e) (Y.change i P) = Y.change i P ∧
      Set.InjOn (Y.act (primeId w ^ e)) (Y.tower (Y.change i P) v) := by
  filter_upwards [C.eventually_isUnit_jacobian_of_jets i hj] with w hw
  obtain ⟨n,hn,hfix,hu⟩ := hw
  exact ⟨n,hn,by rw [← Y.change_act,hfix],C.injOn_tower_of_isUnit_jacobian i hu⟩

theorem eventually_tower_returns_of_jets :
    ∀ᶠ w in cofinite, ∀ Q ∈ Y.tower (Y.change i P) v, Y.Returns Q w :=
  Y.eventually_tower_returns_iff.mpr (C.eventually_injOn_tower_of_jets i hj)

#print axioms eventually_prime_pow_of_towerFilter
#print axioms eventually_jacobian_residue_of_jets
#print axioms eventually_isUnit_jacobian_of_jets
#print axioms eventually_injOn_tower_of_jets
#print axioms eventually_tower_returns_of_jets
end SplitChart
end TorsionFields.Geometry.Model
