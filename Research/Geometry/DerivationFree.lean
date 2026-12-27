import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.LocalRing.Module

noncomputable section

namespace TorsionFields.Geometry.DerivationFree

open IsLocalRing Module TensorProduct

variable {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  (D : ι → A → A)
  (hs : ∀ I : Ideal A, (∀ i a, a ∈ I → D i a ∈ I) → I ≠ ⊤ → I = ⊥)
  (δ : ι → M →+ M) (h : ∀ i a x, δ i (a • x) = D i a • x + a • δ i x)

include hs h

/-- The annihilator of a module with a connection is a differential ideal. -/
theorem annihilator_eq_bot_of_connection [Nontrivial M] : annihilator A M = ⊥ := by
  apply hs
  · intro i a ha
    rw [mem_annihilator] at ha ⊢
    intro x
    simpa only [ha, map_zero, add_zero] using (h i a x).symm
  · rw [Ne, annihilator_eq_top_iff]
    exact not_subsingleton_iff_nontrivial.mpr inferInstance

/-- A common nonzero annihilator suffices; no finiteness is needed in this form. -/
theorem subsingleton_of_connection (ht : ∃ a : A, a ≠ 0 ∧ ∀ x : M, a • x = 0) :
    Subsingleton M := by
  by_contra! hM
  obtain ⟨a, ha, hx⟩ := ht
  have ha' := (mem_annihilator (R := A) (M := M)).mpr hx
  rw [annihilator_eq_bot_of_connection D hs δ h, Ideal.mem_bot] at ha'
  exact ha ha'

/-- Vanishing at the generic point implies vanishing everywhere. -/
theorem subsingleton_of_isTorsion [IsDomain A] [Module.Finite A M]
    (ht : Module.IsTorsion A M) : Subsingleton M := by
  by_contra! hM
  have hp : (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∈ Module.support A M := by
    rw [Module.mem_support_iff_of_finite, annihilator_eq_bot_of_connection D hs δ h]
  obtain ⟨x, hx⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  obtain ⟨a, ha⟩ := ht (x := x)
  exact nonZeroDivisors.ne_zero a.property
    (hx ((Submodule.mem_annihilator_span_singleton x (a : A)).mpr ha))

theorem subsingleton_of_rank_eq_zero [IsDomain A] [Module.Finite A M]
    (ht : Module.rank A M = 0) : Subsingleton M :=
  subsingleton_of_isTorsion D hs δ h (Module.rank_eq_zero_iff_isTorsion.mp ht)

-- A nonzero module is faithful, so the two scalar derivation laws already follow
-- from the connection rule. In particular there is no need to specify a constant ring.
private lemma scalar_laws [Nontrivial M] (i : ι) :
    (∀ a b, D i (a + b) = D i a + D i b) ∧
    (∀ a b, D i (a * b) = D i a * b + a * D i b) := by
  have heq {a b : A} (e : ∀ x : M, a • x = b • x) : a = b := by
    have hab : a - b ∈ annihilator A M := mem_annihilator.mpr fun x ↦ by
      rw [sub_smul, e, sub_self]
    rwa [annihilator_eq_bot_of_connection D hs δ h, Ideal.mem_bot, sub_eq_zero] at hab
  constructor
  · intro a b
    apply heq
    intro x
    apply add_right_cancel (b := (a + b) • δ i x)
    rw [← h, add_smul, map_add, h, h, add_smul, add_smul, add_add_add_comm]
  · intro a b
    apply heq
    intro x
    apply add_right_cancel (b := (a * b) • δ i x)
    rw [← h, mul_smul, h, h, smul_add, add_smul, mul_smul, mul_smul, mul_smul, add_assoc]

omit hs h in
private def relationIdeal {κ : Type*} [Fintype κ] (v : κ → M) : Ideal A :=
  Ideal.span {a | ∃ l : κ → A, (∑ j, l j • v j) = 0 ∧ ∃ j, l j = a}

omit hs h in
private lemma coefficient_mem {κ : Type*} [Fintype κ] (v : κ → M) (l : κ → A)
    (hl : (∑ j, l j • v j) = 0) (j : κ) : l j ∈ relationIdeal v :=
  Ideal.subset_span ⟨l, hl, j, rfl⟩

variable {κ B N : Type*} [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  (f : M →ₗ[A] N) [IsLocalizedModule S f]

omit hs h in
private lemma clear_span (v : κ → M) (hv : Submodule.span B (Set.range (f ∘ v)) = ⊤)
    (x : M) : ∃ t : S, (t : A) • x ∈ Submodule.span A (Set.range v) := by
  rw [Set.range_comp, ← Submodule.localized'_span B S f] at hv
  have hx : f x ∈ (Submodule.span A (Set.range v)).localized' B S f := hv ▸ Submodule.mem_top
  obtain ⟨y, hy, s, e⟩ := (Submodule.mem_localized' _ _ _ _ _).mp hx
  rw [← IsLocalizedModule.mk'_one S f x, IsLocalizedModule.mk'_eq_mk'_iff] at e
  obtain ⟨t, ht⟩ := e
  rw [one_smul] at ht
  refine ⟨t * s, ?_⟩
  change (t * s) • x ∈ _
  rw [mul_smul, ht]
  exact Submodule.smul_of_tower_mem _ t hy

omit hs in
private lemma differentiate_relation [Fintype κ] (v : κ → M) (i : ι)
    (s : A) (b : κ → κ → A) (hb : ∀ j, ∑ k, b j k • v k = s • δ i (v j))
    (l : κ → A) (hl : ∑ j, l j • v j = 0) (k : κ) :
    s * D i (l k) ∈ relationIdeal v := by
  have hrel : ∑ k, (s * D i (l k) + ∑ j, l j * b j k) • v k = 0 := by
    simp only [add_smul, Finset.sum_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k j ↦ (l j * b j k) • v k)]
    simp only [mul_smul, ← Finset.smul_sum, hb, smul_comm s]
    have he := congrArg (δ i) hl
    simp only [map_sum, h, Finset.sum_add_distrib, map_zero] at he
    simpa only [smul_add, smul_zero, Finset.smul_sum, smul_comm s] using
      congrArg (fun z ↦ s • z) he
  have hsum : ∑ j, l j * b j k ∈ relationIdeal v :=
    Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (coefficient_mem v l hl j)
  exact ((relationIdeal v).add_mem_iff_left hsum).mp (coefficient_mem v _ hrel k)

-- We differentiate relations over A itself, clearing the denominators of the
-- connection matrix. This avoids constructing connections on localized modules.
private lemma independent_of_proper [Nontrivial M] [Fintype κ] (v : κ → M)
    (hv : ∀ x : M, ∃ t : S, (t : A) • x ∈ Submodule.span A (Set.range v))
    (hp : (relationIdeal v).map (algebraMap A B) ≠ ⊤) : LinearIndependent A v := by
  classical
  let I : Ideal A := relationIdeal v
  let J := I.map (algebraMap A B)
  let L := J.comap (algebraMap A B)
  have hIL : I ≤ L := Ideal.le_comap_map
  suffices hL : L = ⊥ by
    refine Fintype.linearIndependent_iff.mpr fun l hl j ↦ ?_
    exact Ideal.mem_bot.mp (hL ▸ hIL (coefficient_mem v l hl j))
  refine hs L ?_ (Ideal.comap_ne_top _ hp)
  intro i
  obtain ⟨hadd, hmul⟩ := scalar_laws D hs δ h i
  choose t ht using fun j ↦ hv (δ i (v j))
  let s := ∏ j, t j
  have hgen (j : κ) : (s : A) • δ i (v j) ∈ Submodule.span A (Set.range v) := by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ j)
    change s • δ i (v j) ∈ _
    rw [show s = t j * r from hr, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ r (ht j)
  choose b hb using fun j ↦ (Submodule.mem_span_range_iff_exists_fun A).mp (hgen j)
  have hI (a : A) (ha : a ∈ I) : D i a ∈ L := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l, hl, j, rfl⟩ := ha
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff S B I _).mpr
        ⟨s, s.property, differentiate_relation D δ h v i s b hb l hl j⟩
    | zero =>
      have hz := hadd 0 0
      rw [zero_add, left_eq_add] at hz
      exact hz.symm ▸ L.zero_mem
    | add x y _ _ hx hy => rw [hadd]; exact L.add_mem hx hy
    | smul a x hx ih =>
      rw [smul_eq_mul, hmul]
      exact L.add_mem (L.mul_mem_left _ (hIL hx)) (L.mul_mem_left _ ih)
  intro a ha
  obtain ⟨r, hr, hra⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S B I a).mp ha
  have hd := hI _ hra
  rw [hmul, L.add_mem_iff_right (L.mul_mem_left _ ha)] at hd
  apply (J.unit_mul_mem_iff_mem (IsLocalization.map_units B (⟨r, hr⟩ : S))).mp
  rw [← map_mul]
  exact hd

include S f in
/-- A finite module with a connection is free after any localization which is local.
The generators are lifted from a basis of the closed fiber of that localization. -/
theorem free_of_isLocalizedModule [Module.Finite A M] [IsLocalRing B] : Module.Free B N := by
  classical
  have : Module.Finite B N := Module.Finite.of_isLocalizedModule S f
  rcases subsingleton_or_nontrivial M with hM | hM
  · have := IsLocalizedModule.subsingleton_of_subsingleton S f
    exact Module.Free.of_subsingleton B N
  let k := ResidueField B
  let q := TensorProduct.mk B k N 1
  have hf : Submodule.span B (Set.range f) = ⊤ := by
    simpa only [Set.image_univ] using
      span_eq_top_of_isLocalizedModule B S f (Submodule.span_univ (R := A) (M := M))
  have hq : Submodule.span k (Set.range (q ∘ f)) = ⊤ := by
    have ht := (map_tensorProduct_mk_eq_top (N := Submodule.span B (Set.range f))).mpr hf
    rw [← Submodule.span_image, ← Set.range_comp, eq_top_iff, ← SetLike.coe_subset_coe,
      Submodule.top_coe] at ht
    rw [eq_top_iff]
    exact Set.Subset.trans ht (Submodule.span_subset_span _ _ _)
  obtain ⟨κ, v, _, hsp, hli⟩ := exists_linearIndependent' k (q ∘ f)
  rw [hq] at hsp
  let b := Basis.mk hli hsp.ge
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite κ
  have hv : Submodule.span B (Set.range (f ∘ v)) = ⊤ :=
    span_eq_top_of_tmul_eq_basis _ b fun _ ↦ by simp [b, q]
  have hp : (relationIdeal v).map (algebraMap A B) ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨l, hl, j, rfl⟩
    apply (residue_eq_zero_iff _).mp
    apply Fintype.linearIndependent_iff.mp hli (fun i ↦ residue B (algebraMap A B (l i))) _ j
    have he := congrArg q (congrArg f hl)
    simp only [map_sum, map_smul, LinearMap.map_smul_of_tower, map_zero] at he
    simpa only [Function.comp_apply, show residue B = algebraMap B k from rfl, algebraMap_smul]
      using he
  have hi := independent_of_proper D hs δ h S v (clear_span S f v hv)
    (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) hp)
  exact Module.Free.of_basis (Basis.mk (hi.of_isLocalizedModule B S f) hv.ge)

theorem free_of_connection [Module.Finite A M] [IsLocalRing A] : Module.Free A M := by
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.of_le_isUnit bot_le
  have := isLocalizedModule_id (⊥ : Submonoid A) M A
  exact free_of_isLocalizedModule D hs δ h ⊥ (LinearMap.id : M →ₗ[A] M)

theorem free_atPrime_of_connection [Module.Finite A M] (p : Ideal A) [p.IsPrime] :
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  free_of_isLocalizedModule D hs δ h p.primeCompl (LocalizedModule.mkLinearMap _ M)

theorem flat_of_connection [Module.Finite A M] : Module.Flat A M := by
  apply Module.flat_of_localized_maximal
  intro p hp
  rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl]
  have := free_atPrime_of_connection D hs δ h p
  infer_instance

theorem subsingleton_of_genericFiber [IsDomain A] [Module.Finite A M]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (ht : Subsingleton (K ⊗[A] M)) : Subsingleton M := by
  apply subsingleton_of_isTorsion D hs δ h
  intro x
  obtain ⟨r, hr, e⟩ := (IsLocalizedModule.subsingleton_iff (nonZeroDivisors A)
    (TensorProduct.mk A K M 1)).mp ht x
  exact ⟨⟨r, hr⟩, e⟩

end TorsionFields.Geometry.DerivationFree

#print axioms TorsionFields.Geometry.DerivationFree.subsingleton_of_rank_eq_zero
#print axioms TorsionFields.Geometry.DerivationFree.free_of_connection
#print axioms TorsionFields.Geometry.DerivationFree.free_atPrime_of_connection
#print axioms TorsionFields.Geometry.DerivationFree.flat_of_connection
#print axioms TorsionFields.Geometry.DerivationFree.subsingleton_of_genericFiber
