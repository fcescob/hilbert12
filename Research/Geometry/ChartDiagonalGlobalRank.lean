import Research.Geometry.ChartTangent

/-! A chart whose parameters are actual generators of the section ideal
captures every generic first jet, even though its velocities need not lie
in the integral lattice. This identifies the number of parameters. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt
open ReturnComparison Disk Rigidity.Chart
open scoped Classical Matrix

namespace ChartTangent

/-- The Leibniz rule gives uniqueness on the section ideal even when its
coefficients are not prescribed, since its generators evaluate to zero. -/
lemma ext_on_parameters {O R F J : Type} [CommRing O] [CommRing R] [Field F] [Fintype J]
    (b : O →+* R) (q : R →+* O) (e : O →+* F) (hb : ∀ a, q (b a) = a)
    (r : J → R) (hr : RingHom.ker q = Ideal.span (Set.range r))
    {t u : R →+* DualNumber F} (ht : (Dual.reduce F).comp t = e.comp q)
    (hu : (Dual.reduce F).comp u = e.comp q) (hbase : t.comp b = u.comp b)
    (he : ∀ i, (t (r i)).snd = (u (r i)).snd) : t = u := by
  have ht' (x : R) : (t x).fst = e (q x) := RingHom.congr_fun ht x
  have hu' (x : R) : (u x).fst = e (q x) := RingHom.congr_fun hu x
  have hk (x : R) (hx : x ∈ RingHom.ker q) : t x = u x := by
    rw [hr] at hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hz : q (r j) = 0 := RingHom.mem_ker.mp (by
      rw [hr]
      exact Ideal.subset_span (Set.mem_range_self j))
    rw [map_mul, map_mul]
    apply TrivSqZeroExt.ext
    · rw [fst_mul, fst_mul, ht', ht', hu', hu']
    · rw [DualNumber.snd_mul, DualNumber.snd_mul, ht', ht', hu', hu', hz,
        map_zero, mul_zero, mul_zero, he]
  apply RingHom.ext
  intro x
  have h := hk (x - b (q x)) (by rw [RingHom.mem_ker, map_sub, hb, sub_self])
  rw [map_sub, map_sub, show t (b (q x)) = u (b (q x)) from RingHom.congr_fun hbase _,
    sub_left_inj] at h
  exact h

end ChartTangent

namespace Model.SplitChart
variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {Z : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {I J : Type} [Fintype I] [Fintype J] (C : Y.SplitChart Z ι v I)
  (r : I → C.Germ) (hr : RingHom.ker (sectionEval C.z C.y rfl) = Ideal.span (Set.range r))
  (hx : ∀ i, C.taylor (r i) = MvPowerSeries.X i)

local notation "κ" => (PadicInt.Coe.ringHom (p := p))

include hr hx in
/-- Recover any generic dual-valued lift of the section by reading its
velocities on the actual parameters. -/
lemma jetEval_of_parameters (t : C.Germ →+* DualNumber ℚ_[p])
    (ht : (Dual.reduce ℚ_[p]).comp t = (κ).comp (sectionEval C.z C.y rfl))
    (hb : t.comp (stalkBase C.π C.y) = (Dual.base ℚ_[p]).comp κ) :
    C.jetEval (fun i => (t (r i)).snd) = t := by
  let x (i : I) := (t (r i)).snd
  refine ChartTangent.ext_on_parameters (stalkBase C.π C.y) _ κ
    (sectionEval_stalkBase C.section_eq rfl) r hr (C.jetEval_reduce x) ht
    ((C.jetEval_base x).trans hb.symm) ?_
  intro i
  rw [jetEval_snd, hx]
  change ChartTangent.linear κ (MvPowerSeries.X i) x = x i
  rw [ChartTangent.linear_matrix κ x MvPowerSeries.X i, jacobian_X,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

include hr hx in
theorem jetTangent_surjective_of_parameters [Algebra K ℚ_[p]] (Q : Y.Pt ℚ_[p])
    (hQ : Q.val = sp ι ≫ Z.val) : Function.Surjective (C.jetTangent Q hQ) := by
  intro w
  have he : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ C.z ≫ C.projection = sp (RingHom.id ℚ_[p]) ≫ Q.val := by
    rw [show sp (RingHom.id ℚ_[p]) = 𝟙 _ from Spec.map_id _, Category.id_comp, hQ]
    exact C.generic_eq
  obtain ⟨T, hT, ho, ht⟩ := (Y.tangentVector Q w).exists_pullback_tangent (RingHom.id ℚ_[p])
    C.section_eq he
  let t := Disk.tangentEval ht (y := C.y) rfl
  have hv : C.jetEval (fun i => (t (r i)).snd) = t := C.jetEval_of_parameters r hr hx t
    (Disk.tangentEval_reduce ht rfl) (Disk.tangentEval_stalkBase ht rfl ho)
  refine ⟨fun i => (t (r i)).snd, Y.tangentVector_map_injective Q ?_⟩
  dsimp only
  rw [jetTangent_map, genericJet, jetPoint, hv, show sp t ≫ C.source.fromSpecStalk C.y = T from
    Disk.sp_tangentEval ht rfl, projection, hT, Vector.extendMap, Dual.change_id,
    sp, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

include hr hx in
/-- No relative-dimension hypothesis is necessary: the generic and formal
dual-number parametrizations give the same dimension. -/
theorem card_eq_of_parameters (B : Module.Basis J D (Y.TangentSpace Z)) :
    Fintype.card I = Fintype.card J := by
  let := ι.toAlgebra
  let := (ι.comp (algebraMap K D)).toAlgebra
  have : IsScalarTower K D ℚ_[p] := IsScalarTower.of_algebraMap_eq' rfl
  let Q := Y.change (IsScalarTower.toAlgHom K D ℚ_[p]) Z
  have hQ : Q.val = sp ι ≫ Z.val := rfl
  let e := LinearEquiv.ofBijective (C.jetTangent Q hQ) ⟨C.jetTangent_injective Q hQ,
    C.jetTangent_surjective_of_parameters r hr hx Q hQ⟩
  have h := e.finrank_eq.trans (Y.tangentCoordinates Z B ℚ_[p]).finrank_eq.symm
  rwa [Module.finrank_pi, Module.finrank_pi] at h

#print axioms jetTangent_surjective_of_parameters
#print axioms card_eq_of_parameters
end Model.SplitChart
end TorsionFields.Geometry
