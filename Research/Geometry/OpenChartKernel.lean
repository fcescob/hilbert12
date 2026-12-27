import Research.Geometry.OpenChartLimits
import Research.Geometry.OpenChartSpan
import Research.Geometry.OpenDiskEtaleCentralizer
import Research.Geometry.SignedRayMatrices
import Research.Geometry.WittField

/-! From the arithmetic kernel to equality on an entire component. Clearing
an ideal class uses a common multiplier, not an extra power on the ratio. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReturnComparison OpenDisk
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma KernelRatio.mul_right {S : Set (Row K)} {a b : Id K} (h : KernelRatio S a b) (c : Id K) :
    KernelRatio S (a*c) (b*c) := by
  obtain ⟨α,hα,hk⟩ := h
  exact ⟨α,by rw [map_mul,map_mul,mul_div_mul_right_eq_div,hα],hk⟩

namespace Model.OpenChart
variable {Y : Model K} {v : Place K} {p : ℕ} [Fact p.Prime] {O : Type}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J] [DecidableEq J]
  (C : Y.OpenChart v p O J) {m n : Modulus K}

lemma formal_eq_of_linear (a b : C.returning) (he : C.linear a = C.linear b) :
    C.chart.formalPoint ≫ C.q ≫ Y.ψ a.val = C.chart.formalPoint ≫ C.q ≫ Y.ψ b.val := by
  have h : C.endo a = C.endo b := C.D.eq_of_jacobian (g := C.endo a) (h := C.endo b)
    (C.constant a) (C.constant b) (C.commute a) (C.commute b) he
  have hr (s : C.returning) : C.chart.formalPoint ≫ C.q ≫ Y.ψ s.val =
      sp (C.endo s).toRingHom ≫ C.chart.formalPoint ≫ C.q := by
    rw [← C.uq,← Category.assoc,C.chart.formalPoint_comp (C.uπ _) (C.closed_fixed s),Category.assoc]
    rfl
  rw [hr,hr,h]

/-- After multiplying by a common inverse class, the two operators agree on
our disk. Compose once more by the first operator so that the multiplier
we cancel is itself an invertible return on this disk. -/
theorem act_eq_of_ray {x : Y.X} (hx : x ⤳ C.q C.y) (h : rayMonoid m ≤ C.returning)
    (hu : ∀ a : rayMonoid m, IsUnit (C.linear (Submonoid.inclusion h a)))
    (hn : Deeper m n) (hl : ∀ a b : rayMonoid m, a.val ∈ rayMonoid n → b.val ∈ rayMonoid n →
      KernelRatio (allRows K) a.val b.val → C.linear (Submonoid.inclusion h a) =
        C.linear (Submonoid.inclusion h b)) (a b : PrimeTo n)
    (hab : idealClass n a = idealClass n b) (hk : KernelRatio (allRows K) (awayId a) (awayId b))
    {F : Type} [Field F] [Algebra K F] (P : Y.Pt F) (hP : Y.tangentPoint P ∈ closure {x}) :
    Y.act (awayId a) P = Y.act (awayId b) P := by
  obtain ⟨d,_,hd⟩ := idealClass_exists_integral_coprime_aux n 1 one_ne_zero (idealClass n b)⁻¹
  have ha : awayId a * awayId d ∈ rayMonoid n :=
    containsRay_rayMonoid n (a*d) (by rw [map_mul,hab,hd,mul_inv_cancel])
  have hb : awayId b * awayId d ∈ rayMonoid n :=
    containsRay_rayMonoid n (b*d) (by rw [map_mul,hd,mul_inv_cancel])
  let A : rayMonoid m := ⟨_,hn.subset ha⟩
  let B : rayMonoid m := ⟨_,hn.subset hb⟩
  have he := C.formal_eq_of_linear _ _ (hl A B ha hb (hk.mul_right (awayId d)))
  apply C.act_eq_of_formalPoint hx _ _ _ (hu A) _ P hP
  change C.chart.formalPoint ≫ C.q ≫ Y.ψ (awayId a * awayId d) ≫ Y.ψ (awayId a) =
    C.chart.formalPoint ≫ C.q ≫ Y.ψ (awayId a * awayId d) ≫ Y.ψ (awayId b)
  change C.chart.formalPoint ≫ C.q ≫ Y.ψ (awayId a * awayId d) =
    C.chart.formalPoint ≫ C.q ≫ Y.ψ (awayId b * awayId d) at he
  have he' := congrArg (· ≫ Y.ψ (awayId a)) he
  simp only [Category.assoc,← Y.mul] at he' ⊢
  rwa [show awayId b * awayId d * awayId a = awayId a * awayId d * awayId b by ac_rfl] at he'

variable [Algebra K ℂ] [IsReduced Y.X] {k : Type} [Field k] [CharP k p] [Finite k]
  (A : Y.OpenChart v p (WittVector p k) J)

/-- The arithmetic test only uses the splitting of the base embeddings in
`L`. Neither the closed ordinary point nor its eigenvalues need split there. -/
theorem exists_component_kernel (hσ : A.D.σ = WittVector.frobeniusEquiv p k)
    {x : Y.X} {U : Y.X.Opens} (hz : A.q A.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x})
    (hp : 2 < p) {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (ι : L →+* ℚ_[p])
    (j : Emb K → K →ₐ[ℚ] L) (e : Emb L) (he : ∀ i, e.comp (j i) = i) :
    ∃ n : Modulus K, ∀ a b : PrimeTo n, idealClass n a = idealClass n b →
      KernelRatio (allRows K) (awayId a) (awayId b) → ∀ P : Y.Pt ℂ,
      Y.tangentPoint P ∈ closure {x} → Y.act (awayId a) P = Y.act (awayId b) P := by
  obtain ⟨F,_,_,_,_,_,i,hi,hb⟩ := WittDVR.exists_normedField p k
  obtain ⟨m,h,hs,hm,hu,ht⟩ := A.exists_convergent_ray hσ hz hU i hb
  have hfin := A.finite_span_linear i (A.root_descends i hi)
  have hr : Module.Finite ℚ (Submodule.span ℚ (Set.range (A.matrices i h))) := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ
      (Set.range fun a : A.returning => (A.linear a).map i))
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨Submonoid.inclusion h a,rfl⟩
  obtain ⟨n,hn,heq⟩ := RankTest.matrix_signedRay_kernel ι j hm hp e he hs (A.matrices i h)
    (fun a => (hu a).map i.mapMatrix) hr ht
  refine ⟨n,fun a b hab hk P hP => A.act_eq_of_ray
    (specializes_iff_mem_closure.mpr (hU hz)) h hu hn ?_ a b hab hk P hP⟩
  exact fun r s hr hs hk => Matrix.map_injective hi (heq r s hr hs hk)

#print axioms formal_eq_of_linear
#print axioms act_eq_of_ray
#print axioms exists_component_kernel
end Model.OpenChart
end TorsionFields.Geometry
