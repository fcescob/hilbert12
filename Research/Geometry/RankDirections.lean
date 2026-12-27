import Research.Geometry.RankData
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Localization.BaseChange

/-! Simultaneously independent directions for a finite family of characters. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

open Module Submodule
open scoped Classical nonZeroDivisors

variable {X E V W : Type*} [AddCommGroup X]
  [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] {n : ℕ}

/-- Avoid the eigenvalues after projecting along a left inverse. Integer parameters
suffice, so the perturbation will stay in the original group of inputs. -/
private theorem perturb (f g : E →ₗ[ℚ] W) (hf : LinearMap.ker f = ⊥) :
    ∃ t : ℤ, ∀ u, g u = t • f u → u = 0 := by
  obtain ⟨p, hp⟩ := f.exists_leftInverse_of_injective hf
  obtain ⟨t, ht⟩ := ((End.finite_hasEigenvalue (p.comp g)).preimage
    (Int.cast_injective (α := ℚ)).injOn).exists_notMem
  refine ⟨t, fun u hu => ?_⟩
  by_contra hne
  apply ht
  apply End.hasEigenvalue_of_hasEigenvector (x := u)
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, hne⟩
  have hpu : p (f u) = u := LinearMap.congr_fun hp u
  rw [LinearMap.comp_apply, hu, map_zsmul, hpu, Int.cast_smul_eq_zsmul]

/-- If every evaluation has a kernel, one nonzero coefficient vector has all
its values in the range of a single evaluation. -/
private theorem bounded_direction (F : X →+ (E →ₗ[ℚ] W))
    (h : ∀ x, ∃ a, a ≠ 0 ∧ F x a = 0) :
    ∃ a, a ≠ 0 ∧ ∃ x, ∀ y, F y a ∈ LinearMap.range (F x) := by
  let good : Set (Submodule ℚ E) := {S | ∃ x, ∀ u ∈ S, F x u = 0 → u = 0}
  have hgood : good.Nonempty := ⟨⊥, 0, fun _ hu _ => (mem_bot ℚ).mp hu⟩
  obtain ⟨S, ⟨x, hx⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance good hgood
  obtain ⟨a, ha, hxa⟩ := h x
  refine ⟨a, ha, x, fun y => ?_⟩
  by_contra hy
  have hy0 : F y a ≠ 0 := fun he => hy (he ▸ (LinearMap.range (F x)).zero_mem)
  -- Modulo the new line the old independent space is still independent at x.
  let L := ℚ ∙ F y a
  have hinj : LinearMap.ker (L.mkQ.comp ((F x).domRestrict S)) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    rw [LinearMap.comp_apply, LinearMap.domRestrict_apply, mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hu
    obtain ⟨b, hb⟩ := mem_span_singleton.mp hu
    have hb0 : b = 0 := by
      by_contra hne
      exact hy (((LinearMap.range (F x)).smul_mem_iff hne).mp ⟨u, hb.symm⟩)
    apply Subtype.ext
    exact hx u u.property (by rw [← hb, hb0, zero_smul])
  obtain ⟨t, ht⟩ := perturb _ (L.mkQ.comp ((F y).domRestrict S)) hinj
  let z := y - t • x
  have hza : F z a = F y a := by
    rw [show z = y - t • x from rfl, map_sub, map_zsmul, LinearMap.sub_apply,
      LinearMap.smul_apply, hxa, smul_zero, sub_zero]
  -- At z we can adjoin a to S, contradicting maximality.
  apply hmax (S ⊔ ℚ ∙ a) ⟨z, ?_⟩
  · exact lt_of_le_not_ge le_sup_left fun hle =>
      ha (hx a (hle (mem_sup_right (mem_span_singleton_self a))) hxa)
  intro w hw he
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hw
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
  rw [map_add, map_smul, hza] at he
  have hu0 : u = 0 := by
    have hq : L.mkQ (F z u) = 0 := by
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, eq_neg_of_add_eq_zero_left he]
      exact L.neg_mem (L.smul_mem c (mem_span_singleton_self _))
    rw [show z = y - t • x from rfl, map_sub, map_zsmul, LinearMap.sub_apply,
      LinearMap.smul_apply, map_sub, map_zsmul, sub_eq_zero] at hq
    exact congrArg Subtype.val (ht ⟨u, hu⟩ hq)
  rw [hu0, map_zero, zero_add, smul_eq_zero_iff_left hy0] at he
  rw [hu0, he, zero_smul, zero_add]

private theorem independent_modulo (F : X →+ (E →ₗ[ℚ] W))
    (h : ¬∃ a, a ≠ 0 ∧ ∃ P : Submodule ℚ W, FiniteDimensional ℚ P ∧ ∀ x, F x a ∈ P)
    (P : Submodule ℚ W) [FiniteDimensional ℚ P] :
    ∃ y, ∀ a, F y a ∈ P → a = 0 := by
  let G : X →+ (E →ₗ[ℚ] W ⧸ P) := {
    toFun := fun x => P.mkQ.comp (F x)
    map_zero' := by rw [map_zero, LinearMap.comp_zero]
    map_add' := fun x y => by rw [map_add, LinearMap.comp_add] }
  by_contra! hdep
  have hG : ∀ x, ∃ a, a ≠ 0 ∧ G x a = 0 := by
    intro x
    obtain ⟨a, ha, ha0⟩ := hdep x
    exact ⟨a, ha0, (Submodule.Quotient.mk_eq_zero P).mpr ha⟩
  obtain ⟨a, ha, x, hx⟩ := bounded_direction G hG
  apply h
  refine ⟨a, ha, P ⊔ LinearMap.range (F x), finiteDimensional_sup _ _, fun y => ?_⟩
  obtain ⟨b, hb⟩ := hx y
  change P.mkQ (F x b) = P.mkQ (F y a) at hb
  have hsub : F y a - F x b ∈ P := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub, hb, sub_self]
  exact mem_sup.mpr ⟨_, hsub, _, ⟨b, rfl⟩, sub_add_cancel _ _⟩

/-- No divisibility of the inputs is needed. In particular this applies directly
on an additive subgroup of a rational vector space. -/
theorem additive_dichotomy (f : Fin n → X →+ W) :
    (∃ a : Fin n → ℚ, a ≠ 0 ∧ ∃ P : Submodule ℚ W, FiniteDimensional ℚ P ∧
      ∀ x, (∑ j, a j • f j x) ∈ P) ∨
    ∀ r : ℕ, ∃ x : Fin r → X,
      LinearIndependent ℚ (fun ij : Fin r × Fin n => f ij.2 (x ij.1)) := by
  let F : X →+ ((Fin n → ℚ) →ₗ[ℚ] W) := {
    toFun := fun x => Fintype.linearCombination ℚ (fun j => f j x)
    map_zero' := by ext; simp [Fintype.linearCombination_apply]
    map_add' := fun x y => by
      ext; simp [Fintype.linearCombination_apply, smul_add, Finset.sum_add_distrib] }
  apply or_iff_not_imp_left.mpr
  intro h r
  induction r with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ r ih =>
    obtain ⟨x, hx⟩ := ih
    let v := fun ij : Fin r × Fin n => f ij.2 (x ij.1)
    let P := span ℚ (Set.range v)
    have : FiniteDimensional ℚ P := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
    obtain ⟨y, hy⟩ := independent_modulo F h P
    refine ⟨Fin.cons y x, Fintype.linearIndependent_iff.mpr ?_⟩
    intro a ha
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ] at ha
    have h0 : (fun j => a (0, j)) = 0 := by
      apply hy
      change (∑ j, a (0, j) • f j y) ∈ P
      rw [eq_neg_of_add_eq_zero_left ha]
      exact P.neg_mem (P.sum_mem fun i _ => P.sum_mem fun j _ =>
        P.smul_mem _ (subset_span (Set.mem_range_self (f := v) (i, j))))
    have htail : ∑ ij : Fin r × Fin n, a (ij.1.succ, ij.2) • v ij = 0 := by
      rw [Fintype.sum_prod_type]
      have hz : ∀ j, a (0, j) = 0 := congrFun h0
      simpa only [hz, zero_smul, Finset.sum_const_zero, zero_add] using ha
    rintro ⟨i, j⟩
    cases i using Fin.cases with
    | zero => exact congrFun h0 j
    | succ i =>
      exact Fintype.linearIndependent_iff.mp hx (fun ij => a (ij.1.succ, ij.2)) htail (i, j)

/-- The linear version, with the finite-dimensional range stated intrinsically. -/
theorem linear_dichotomy (f : Fin n → V →ₗ[ℚ] W) :
    (∃ a : Fin n → ℚ, a ≠ 0 ∧ FiniteDimensional ℚ (LinearMap.range (∑ j, a j • f j))) ∨
    ∀ r : ℕ, ∃ x : Fin r → V,
      LinearIndependent ℚ (fun ij : Fin r × Fin n => f ij.2 (x ij.1)) := by
  rcases additive_dichotomy (fun j => (f j).toAddMonoidHom) with ⟨a, ha, P, hP, hp⟩ | h
  · left
    refine ⟨a, ha, finiteDimensional_of_le (S₂ := P) ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact hp x
  · exact Or.inr h

private theorem clear_coefficients {ι : Type*} [Finite ι] {a : ι → ℚ} (ha : a ≠ 0) :
    ∃ b : ι → ℤ, b ≠ 0 ∧ ∃ t : ℚ, ∀ i, (b i : ℚ) = t * a i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ a
  have hd' : ∀ i, ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * a i := by
    intro i
    obtain ⟨z, hz⟩ := hd i
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose b hb using hd'
  refine ⟨b, ?_, d.val, hb⟩
  intro hb0
  apply ha
  funext i
  apply (mul_eq_zero.mp (show (d.val : ℚ) * a i = 0 by rw [← hb, hb0]; simp)).resolve_left
  exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)

private theorem sum_integer_multiple {ι : Type*} [Fintype ι] {a : ι → ℚ} {b : ι → ℤ}
    {t : ℚ} (hb : ∀ i, (b i : ℚ) = t * a i) (v : ι → W) :
    ∑ i, b i • v i = t • ∑ i, a i • v i := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Int.cast_smul_eq_zsmul ℚ, hb, mul_smul]

variable {B : Type*} [AddCommGroup B]

/-- A rational relation in the tensor product becomes an actual relation in
`B` after clearing denominators and killing the resulting torsion element. -/
private theorem block_relation (P : Submodule ℚ (TensorProduct ℤ ℚ B)) [FiniteDimensional ℚ P]
    (y : Fin (finrank ℚ P + 1) → B) (hy : ∀ i, TensorProduct.mk ℤ ℚ B 1 (y i) ∈ P) :
    ∃ b : Fin (finrank ℚ P + 1) → ℤ, b ≠ 0 ∧ ∑ i, b i • y i = 0 := by
  let q := TensorProduct.mk ℤ ℚ B 1
  let v : Fin (finrank ℚ P + 1) → P := fun i => ⟨q (y i), hy i⟩
  have hdep : ¬ LinearIndependent ℚ v := by
    intro h
    exact Nat.not_succ_le_self _ (by simpa only [Fintype.card_fin] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨b, hb, t, ht⟩ := clear_coefficients (a := a) (fun h => hi (congrFun h i))
  have hq : q (∑ i, b i • y i) = 0 := by
    rw [map_sum]
    simp_rw [map_zsmul]
    rw [sum_integer_multiple ht (fun i => q (y i))]
    have hv : ∑ i, a i • q (y i) = 0 := by
      simpa only [map_sum, map_smul, subtype_apply, map_zero, v] using congrArg P.subtype ha
    rw [hv, smul_zero]
  obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ q).mp hq
  refine ⟨fun i => d.val * b i, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    exact fun h => mul_ne_zero (nonZeroDivisors.ne_zero d.property) hj (congrFun h j)
  · simpa only [Submonoid.smul_def, Finset.smul_sum, smul_smul] using hd

/-- Integer relations for arbitrary abelian groups. The finite-rank alternative
has uniform block size and gives exact relations, not just relations up to torsion. -/
theorem abelian_dichotomy (f : Fin n → X →+ B) :
    (∃ a : Fin n → ℤ, a ≠ 0 ∧ ∃ m : ℕ, ∀ x : Fin (m+1) → X,
      ∃ b : Fin (m+1) → ℤ, b ≠ 0 ∧ ∑ i, b i • (∑ j, a j • f j (x i)) = 0) ∨
    ∀ r : ℕ, ∃ x : Fin r → X, ∀ a : Fin r → Fin n → ℤ,
      (∑ i, ∑ j, a i j • f j (x i)) = 0 → a = 0 := by
  let q := TensorProduct.mk ℤ ℚ B 1
  let g := fun j => q.toAddMonoidHom.comp (f j)
  rcases additive_dichotomy g with ⟨a, ha, P, hP, hp⟩ | h
  · obtain ⟨b, hb, t, ht⟩ := clear_coefficients ha
    refine Or.inl ⟨b, hb, finrank ℚ P, fun x => block_relation P _ ?_⟩
    intro i
    rw [map_sum]
    simp_rw [map_zsmul]
    rw [sum_integer_multiple ht (fun j => q (f j (x i)))]
    exact P.smul_mem _ (hp (x i))
  · right
    intro r
    obtain ⟨x, hx⟩ := h r
    refine ⟨x, fun a ha => ?_⟩
    have hq : ∑ ij : Fin r × Fin n, (a ij.1 ij.2 : ℚ) • g ij.2 (x ij.1) = 0 := by
      rw [Fintype.sum_prod_type]
      simpa only [map_sum, map_zsmul, map_zero, Int.cast_smul_eq_zsmul, g,
        AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe] using congrArg q ha
    funext i j
    exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hx
      (fun ij => (a ij.1 ij.2 : ℚ)) hq (i, j))

/-- Either a nontrivial monomial has finite rational rank, or the prescribed
number of inputs has jointly multiplicatively independent coordinates. -/
theorem multiplicative_dichotomy {A D : Type*} [CommGroup A] [Field D]
    (f : Fin n → A →* Dˣ) (r : ℕ) :
    (∃ a : Fin n → ℤ, a ≠ 0 ∧ ∃ m : ℕ, ∀ x : Fin (m+1) → A,
      ∃ b : Fin (m+1) → ℤ, b ≠ 0 ∧ (∏ i, (∏ j, f j (x i) ^ a j) ^ b i) = 1) ∨
    ∃ x : Fin r → A, Independent (fun i j => (f j (x i) : D)) := by
  rcases abelian_dichotomy (fun j => MonoidHom.toAdditive (f j)) with ⟨a, ha, m, hm⟩ | h
  · refine Or.inl ⟨a, ha, m, fun x => ?_⟩
    obtain ⟨b, hb, hb0⟩ := hm (fun i => Additive.ofMul (x i))
    refine ⟨b, hb, Additive.ofMul.injective ?_⟩
    simp only [ofMul_prod, ofMul_zpow, ofMul_one]
    exact hb0
  · obtain ⟨x, hx⟩ := h r
    refine Or.inr ⟨fun i => Additive.toMul (x i), fun i j => Units.ne_zero _, fun a ha => ?_⟩
    have hprod : (∏ i, ∏ j, f j (Additive.toMul (x i)) ^ a i j) = 1 := by
      apply Units.ext
      simpa only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one] using ha
    apply hx a
    simpa only [ofMul_prod, ofMul_zpow, ofMul_one, MonoidHom.toAdditive_apply_apply]
      using congrArg Additive.ofMul hprod

end TorsionFields.Geometry.RankTest
