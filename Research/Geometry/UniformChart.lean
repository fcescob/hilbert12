import Research.Geometry.VerticalBranch
import Research.Geometry.Purity
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.RingHom.Etale

/-! Purity for finite covers of an affine étale chart in characteristic zero. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open IsLocalRing

variable {k σ A B C : Type*} [Field k] [CharZero k] [Finite σ]
  [CommRing A] [CommRing B] [CommRing C]

section Fiber

variable [Algebra B C]

/-- The affine version of `Clear` at every point over `q`. -/
def ClearOver (C : Type*) [CommRing C] [Algebra B C] (q : Ideal B) [q.IsPrime] : Prop :=
  ∀ (r : Ideal C) [r.IsPrime] [r.LiesOver q],
    (maximalIdeal (Localization.AtPrime q)).map
      (Localization.localRingHom q r (algebraMap B C) (r.over_def q)) =
        maximalIdeal (Localization.AtPrime r)

/-- The residue extensions are finite and separable, so the maximal-ideal test suffices. -/
theorem ClearOver.isUnramifiedIn [Algebra k B] [Module.Finite B C] {q : Ideal B} [q.IsPrime]
    (h : ClearOver C q) : Algebra.IsUnramifiedIn C q := by
  intro r hr hrq
  let := Localization.AtPrime.algebraOfLiesOver q r
  have : CharZero q.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap k q.ResidueField).injective
  refine (Algebra.isUnramifiedAt_iff_map_eq B q r).mpr ⟨inferInstance, ?_⟩
  have he := h r
  rw [← Localization.AtPrime.algebraMap_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq] at he
  exact he

/-- Check reducedness of a fiber on its localizations, without requiring flatness. -/
theorem reduced_fiber_of_unramified [Module.Finite B C] {q : Ideal B} [q.IsPrime]
    (h : Algebra.IsUnramifiedIn C q) : IsReduced (q.Fiber C) := by
  have : Algebra.FormallyUnramified q.ResidueField (q.Fiber C) := by
    apply Algebra.formallyUnramified_iff_forall.mpr
    intro x
    let : Algebra C (q.Fiber C) := Algebra.TensorProduct.rightAlgebra
    have hl := Ideal.under_liesOver_of_liesOver C x.asIdeal q
    have := h (x.asIdeal.under C) inferInstance hl
    exact Algebra.IsUnramifiedAt.residueField q (x.asIdeal.under C) x.asIdeal rfl
  exact Algebra.FormallyUnramified.isReduced_of_field q.ResidueField _

end Fiber

section Contraction

variable [Algebra A B] [IsDomain A] [IsDomain B]

/-- Incomparability for integral extensions bounds the height upstairs. -/
theorem height_one_of_under_height_one [Algebra.IsIntegral A B] [FaithfulSMul A B]
    (q : Ideal B) [q.IsPrime] (h : (q.under A).height = 1) : q.height = 1 := by
  have hn : q ≠ ⊥ := fun he ↦ Ideal.ne_bot_of_height_eq_one h (by rw [he, Ideal.under_bot])
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))
  apply (Ideal.height_le_iff (n := 1)).mpr
  intro r hr hrq
  have ht : (r.under A).height < 1 := (Ideal.height_le_iff (n := 1)).mp h.le _ inferInstance
    (Ideal.IsIntegral.under_lt_under hrq)
  have he : r = ⊥ := by
    by_contra hne
    exact ht.not_ge (Order.one_le_iff_ne_zero.mpr
      (Ideal.height_eq_zero_iff_eq_bot.not.mpr (Ideal.under_ne_bot A hne)))
  rw [he, Ideal.height_bot]
  exact zero_lt_one

variable [Algebra k A] [Module.Finite A B] [Algebra.Etale A B]
  [Algebra B C] [Module.Finite B C] [Algebra A C] [IsScalarTower A B C]

include k in
/-- Transfer the local tests along the fixed finite étale chart. -/
private theorem unramifiedIn_chart (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (h : ∀ q : PrimeSpectrum B, q.asIdeal.height = 1 → q.asIdeal.LiesOver p →
      ClearOver C q.asIdeal) : Algebra.IsUnramifiedIn C p := by
  let : Algebra k B := Algebra.compHom B (algebraMap k A)
  intro r hr hrp
  have hl := Ideal.under_liesOver_of_liesOver B r p
  have hh := height_one_of_under_height_one (r.under B) ((r.under B).over_def p ▸ hp :
    ((r.under B).under A).height = 1)
  have := (h ⟨r.under B, inferInstance⟩ hh hl).isUnramifiedIn (k := k) r hr inferInstance
  exact Algebra.IsUnramifiedAt.comp (r.under B) r

end Contraction

section Purity

variable [Algebra (MvPolynomial σ k) A] [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [IsDomain C] [IsIntegrallyClosed C]

private theorem etale_of_unramifiedIn [Algebra A C] [Module.Finite A C] [FaithfulSMul A C]
    (s : MvPolynomial σ k) [IsLocalization.Away s A]
    (h : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → Algebra.IsUnramifiedIn C p) :
    Algebra.Etale A C := by
  let : Algebra k C := Algebra.compHom C (algebraMap k A)
  have : IsScalarTower k A C := .of_algebraMap_eq' rfl
  exact etale_of_height_one_reduced (.powers s) fun p _ hp ↦
    reduced_fiber_of_unramified (h p hp)

private theorem away_tower {R D : Type*} [CommRing R] [CommRing D] [Algebra R D] (a : R) :
    letI := (Localization.awayMap (algebraMap R D) a).toAlgebra
    IsScalarTower R (Localization.Away a) (Localization.Away (algebraMap R D a)) := by
  let D' := Localization.Away (algebraMap R D a)
  let : Algebra (Localization.Away a) D' := (Localization.awayMap (algebraMap R D) a).toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change algebraMap R D' = (Localization.awayMap (algebraMap R D) a).comp _
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp]
  exact IsScalarTower.algebraMap_eq R D D'

private theorem etale_away_of_unramifiedIn [Algebra A C] [Module.Finite A C] [FaithfulSMul A C]
    (s t : MvPolynomial σ k) [IsLocalization.Away s A]
    (ht : algebraMap (MvPolynomial σ k) A t ≠ 0)
    (h : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → algebraMap (MvPolynomial σ k) A t ∉ p →
      Algebra.IsUnramifiedIn C p) :
    Algebra.Etale A (Localization.Away (algebraMap A C (algebraMap (MvPolynomial σ k) A t))) := by
  let a := algebraMap (MvPolynomial σ k) A t
  let A' := Localization.Away a
  let C' := Localization.Away (algebraMap A C a)
  let : Algebra A' C' := (Localization.awayMap (algebraMap A C) a).toAlgebra
  have : IsScalarTower A A' C' := away_tower a
  have : FaithfulSMul A' C' := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    apply (IsLocalization.Away.map_injective_iff C' (S := A') (algebraMap A C) a).mpr
    intro x hx
    rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] at hx
    exact ⟨0, by rw [hx, mul_zero]⟩
  have hn : algebraMap A C a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr ht
  have := IsLocalization.Away.isDomain C' hn
  have := isIntegrallyClosed_of_isLocalization C' (.powers <| algebraMap A C a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  have : Module.Finite A' C' := .of_isLocalization A C (.powers a)
  have : IsScalarTower k (MvPolynomial σ k) A' := .to₁₂₄ _ _ A _
  have : IsLocalization.Away (s * t) A' := IsLocalization.Away.mul' A A' s t
  have : Algebra.Etale A' C' := by
    apply etale_of_unramifiedIn (s * t)
    intro p hp hheight
    have ht' : a ∉ p.under A := fun ha ↦ hp.ne_top
      (p.eq_top_of_isUnit_mem ha (IsLocalization.Away.algebraMap_isUnit a))
    have hp' : (p.under A).height = 1 := (IsLocalization.height_under (.powers a) p).trans hheight
    intro r hr hrp
    have := Ideal.LiesOver.trans r p (p.under A)
    have := h (p.under A) hp' ht' (r.under C) inferInstance
      (Ideal.under_liesOver_of_liesOver C r _)
    have : Algebra.IsUnramifiedAt A r := Algebra.IsUnramifiedAt.comp (r.under C) r
    exact Algebra.IsUnramifiedAt.of_restrictScalars A r
  exact Algebra.Etale.comp A A' C'

omit [CharZero k] [Finite σ] [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A] in
private theorem chart_domain [Nontrivial A] (s : MvPolynomial σ k) [IsLocalization.Away s A] :
    IsDomain A ∧ Function.Injective (algebraMap (MvPolynomial σ k) A) := by
  have hs : s ≠ 0 := fun he ↦ (IsLocalization.Away.algebraMap_isUnit (S := A) s).ne_zero
    (by rw [he, map_zero])
  exact ⟨IsLocalization.Away.isDomain A hs,
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hs)⟩

variable [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
  [Algebra B C] [Module.Finite B C] [FaithfulSMul B C]

/-- Purity on the chart. The finite normal domain `C` need not be assumed flat over `B`. -/
theorem etale_of_clearOver (s : MvPolynomial σ k) [IsLocalization.Away s A]
    (h : ∀ q : PrimeSpectrum B, q.asIdeal.height = 1 → ClearOver C q.asIdeal) :
    Algebra.Etale B C := by
  have := (algebraMap A B).domain_nontrivial
  have := (chart_domain (A := A) s).1
  let : Algebra A C := Algebra.compHom C (algebraMap A B)
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Module.Finite A C := .trans B _
  have := FaithfulSMul.trans A B C
  have : Algebra.Etale A C := etale_of_unramifiedIn s fun p _ hp ↦
    unramifiedIn_chart (k := k) p hp fun q hq _ ↦ h q hq
  exact Algebra.Etale.of_restrictScalars A B C

/-- The same criterion after shrinking by a polynomial: the test is made on the
original local rings, and the conclusion concerns the actual restricted map. -/
theorem etale_away_of_clearOver (s t : MvPolynomial σ k) [IsLocalization.Away s A] (ht : t ≠ 0)
    (h : ∀ q : PrimeSpectrum B, q.asIdeal.height = 1 →
      algebraMap A B (algebraMap (MvPolynomial σ k) A t) ∉ q.asIdeal → ClearOver C q.asIdeal) :
    (Localization.awayMap (algebraMap B C)
      (algebraMap A B (algebraMap (MvPolynomial σ k) A t))).Etale := by
  have := (algebraMap A B).domain_nontrivial
  obtain ⟨_, hi⟩ := chart_domain (A := A) s
  let : Algebra A C := Algebra.compHom C (algebraMap A B)
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Module.Finite A C := .trans B _
  have := FaithfulSMul.trans A B C
  let a := algebraMap (MvPolynomial σ k) A t
  let b := algebraMap A B a
  let C' := Localization.Away (algebraMap B C b)
  have : IsScalarTower A B C' := .to₁₂₄ A B C C'
  have : Algebra.Etale A C' := by
    apply etale_away_of_unramifiedIn (C := C) s t ((map_ne_zero_iff _ hi).mpr ht)
    intro p hp hheight ha
    apply unramifiedIn_chart (B := B) (k := k) p hheight
    intro q hq hqp
    apply h q hq
    rw [q.asIdeal.over_def p] at ha
    exact ha
  have := Algebra.Etale.of_restrictScalars A B C'
  let B' := Localization.Away b
  let : Algebra B' C' := (Localization.awayMap (algebraMap B C) b).toAlgebra
  have : IsScalarTower B B' C' := away_tower b
  exact Algebra.Etale.of_restrictScalars B B' C'

end Purity

section Uniform

variable [Algebra (MvPolynomial σ k) A] [IsDomain B] [Algebra A B] [Module.Finite A B]

omit [CharZero k] [Finite σ] in
private theorem polynomial_vanishing_on (s : MvPolynomial σ k) [IsLocalization.Away s A]
    {T : Set (PrimeSpectrum B)} (hT : T.Finite) (hh : ∀ q ∈ T, q.asIdeal.height = 1) :
    ∃ t : MvPolynomial σ k, t ≠ 0 ∧
      ∀ q ∈ T, algebraMap A B (algebraMap (MvPolynomial σ k) A t) ∈ q.asIdeal := by
  have := (algebraMap A B).domain_nontrivial
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert q T _ _ ih =>
    obtain ⟨u, hu, hmem⟩ := ih fun x hx ↦ hh x (Set.mem_insert_of_mem _ hx)
    have hq := Ideal.under_ne_bot A (Ideal.ne_bot_of_height_eq_one (hh q (Set.mem_insert q T)))
    have hq' : ((q.asIdeal.under A).under (MvPolynomial σ k)) ≠ ⊥ := by
      intro he
      apply hq
      rw [← IsLocalization.map_under (.powers s) A (q.asIdeal.under A), he, Ideal.map_bot]
    obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hq'
    refine ⟨v * u, mul_ne_zero hv₀ hu, ?_⟩
    intro x hx
    rw [map_mul, map_mul]
    rcases hx with rfl | hx
    · exact x.asIdeal.mul_mem_right _ hv
    · exact x.asIdeal.mul_mem_left _ (hmem x hx)

universe u

/-- A single dense principal open pulled back from affine space avoids all the
specified divisors. The polynomial is chosen before the cover or its structure
map, so the open works simultaneously for an arbitrary family of covers. -/
theorem exists_uniform_etale_chart [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
    [Algebra.Etale A B] (s : MvPolynomial σ k) [IsLocalization.Away s A]
    {T : Set (PrimeSpectrum B)} (hT : T.Finite) (hh : ∀ q ∈ T, q.asIdeal.height = 1) :
    ∃ t : MvPolynomial σ k, t ≠ 0 ∧
      let b := algebraMap A B (algebraMap (MvPolynomial σ k) A t)
      Dense (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) ∧
      (∀ q ∈ T, b ∈ q.asIdeal) ∧
      ∀ (C : Type u) [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra B C]
        [Module.Finite B C] [FaithfulSMul B C],
        (∀ q : PrimeSpectrum B, q.asIdeal.height = 1 → q ∉ T → ClearOver C q.asIdeal) →
        (Localization.awayMap (algebraMap B C) b).Etale := by
  obtain ⟨t, ht, hmem⟩ := polynomial_vanishing_on (A := A) s hT hh
  refine ⟨t, ht, ?_, hmem, ?_⟩
  · have := (algebraMap A B).domain_nontrivial
    obtain ⟨_, hi⟩ := chart_domain (A := A) s
    apply (PrimeSpectrum.basicOpen _).isOpen.dense
    rw [Set.nonempty_iff_ne_empty, Ne, TopologicalSpace.Opens.coe_eq_empty,
      PrimeSpectrum.basicOpen_eq_bot_iff, isNilpotent_iff_eq_zero,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B), map_eq_zero_iff _ hi]
    exact ht
  · intro C _ _ _ _ _ _ h
    exact etale_away_of_clearOver (A := A) s t ht fun q hq hnot ↦
      h q hq fun hqT ↦ hnot (hmem q hqT)

end Uniform

#print axioms etale_of_clearOver
#print axioms etale_away_of_clearOver
#print axioms exists_uniform_etale_chart
end TorsionFields.Geometry.VerticalBranch
