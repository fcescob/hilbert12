import Research.Geometry.SignedRayFilter
import Research.Geometry.SemisimpleFamilyContinuity
import Research.Geometry.Dimension

/-! Passing from additive and multiplicative character rigidity on signed rays to
rigidity of a commuting matrix action over an algebraically closed local field. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 Filter Module Module.End SemisimpleFamily
open scoped Classical Topology Matrix

variable {K F : Type} [Field K] [NumberField K] [NormedField F] [CharZero F] {m : Modulus K}
  {J : Type} [Fintype J] [DecidableEq J] (M : rayMonoid m →* Matrix J J F)
  (hu : ∀ a, IsUnit (M a)) (hr : Module.Finite ℚ (Submodule.span ℚ (Set.range M)))
  (ht : Tendsto M (signedRayFilter m) (𝓝 1))

include hr ht in
private lemma entry_limits (v : J → F) (k : J) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (M a *ᵥ v) k)) ∧
      Tendsto (fun a => (M a *ᵥ v) k) (signedRayFilter m) (𝓝 (v k)) := by
  constructor
  · let L := (entry v k).restrictScalars ℚ
    change Module.Finite ℚ (Submodule.span ℚ (Set.range (L ∘ M)))
    rw [Set.range_comp, ← Submodule.map_span]
    exact Module.Finite.map _ _
  · have h := ((continuous_entry v k).tendsto 1).comp ht
    rw [show entry v k 1 = v k from congrFun (Matrix.one_mulVec _) k] at h
    exact h

include hu hr ht in
private lemma normalized_character {v : J → F} (hv : v ≠ 0) {c : rayMonoid m → F}
    (he : ∀ i, M i *ᵥ v = c i • v) :
    ∃ (χ : rayMonoid m →* Fˣ) (z : J → F) (k : J),
      (∀ i, (χ i : F) = c i) ∧ v k ≠ 0 ∧ z k = 1 ∧ (∀ i, M i *ᵥ z = c i • z) ∧
      Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (χ a).val)) ∧
      Tendsto (fun a => (χ a).val) (signedRayFilter m) (𝓝 1) := by
  let f : rayMonoid m →* End F (J → F) := Matrix.toLinAlgEquiv'.toMonoidHom.comp M
  obtain ⟨χ, hχ⟩ := eigencharacter f
    (fun i => (hu i).map Matrix.toLinAlgEquiv') hv he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  let z := (v k)⁻¹ • v
  have hz : z k = 1 := inv_mul_cancel₀ hk
  have hez (i) : M i *ᵥ z = c i • z := by
    rw [show z = _ from rfl, Matrix.mulVec_smul, he, smul_comm]
  have heq : (fun a => (χ a).val) = (fun a => (M a *ᵥ z) k) := by
    funext a
    rw [hez, Pi.smul_apply, hz, smul_eq_mul, mul_one, hχ]
  have h := entry_limits M hr ht z k
  rw [← heq, hz] at h
  exact ⟨χ, z, k, hχ, hk, hz, hez, h⟩

variable [IsAlgClosed F]

include hu hr ht in
/-- On a nonscalar joint block a second-kernel vector gives a nonzero additive
character. Its numerator is a matrix entry in fixed coordinates. -/
theorem signedRay_matrix_semisimple
    (hdiv : ∀ (χ : rayMonoid m →* Fˣ),
      Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (χ a).val)) →
      ∀ L : rayMonoid m → F, Module.Finite ℚ (Submodule.span ℚ (Set.range L)) →
      Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => L a / (χ a).val)))
    (hadd : ∀ a : rayMonoid m →* Multiplicative F,
      Module.Finite ℚ (Submodule.span ℚ (Set.range fun i => (a i).toAdd)) →
      Tendsto (fun i => (a i).toAdd) (signedRayFilter m) (𝓝 0) → a = 1) :
    ∀ i, IsSemisimple (Matrix.toLin' (M i)) := by
  let f := Matrix.toLinAlgEquiv'.toMonoidHom.comp M
  by_contra! h
  obtain ⟨c, u, ⟨j, hj⟩, he⟩ := second_kernel_of_isAlgClosed f
    (fun i j => (Commute.all i j).map f) h
  let v := f j u - c j • u
  obtain ⟨χ, z, k, hχ, hvk, hz, hez, hfin, hlim⟩ :=
    normalized_character M hu hr ht (v := v) hj (fun i => he i j)
  let w := u - u k • z
  have hw : w k = 0 := by simp [w, hz]
  have hdiff (i) : f i w - c i • w = f i u - c i • u := by
    have hezi : f i z = c i • z := hez i
    simp only [w, map_sub, map_smul, hezi, smul_sub, smul_comm (u k) (c i),
      sub_sub_sub_cancel_right]
  have h2 (i l) : f i (f l w - (χ l : F) • w) = (χ i : F) • (f l w - (χ l : F) • w) := by
    rw [hχ, hχ, hdiff, he]
  obtain ⟨a, ha⟩ := offDiagonal_character f χ w h2 (LinearMap.proj k) hw
  obtain ⟨hnum, hnt⟩ := entry_limits M hr ht w k
  have heq : (fun i => (a i).toAdd) = (fun i => (M i *ᵥ w) k / (χ i).val) := funext ha
  have htr := hnt.div hlim one_ne_zero
  rw [hw, zero_div] at htr
  have hzero := hadd a (by rw [heq]; exact hdiv χ hfin _ hnum) (by rw [heq]; exact htr)
  have hzj : (f j w) k = 0 := by
    have hj0 := ha j
    rw [hzero, MonoidHom.one_apply, toAdd_one] at hj0
    exact (div_eq_zero_iff.mp hj0.symm).resolve_right (χ j).ne_zero
  apply hvk
  have h := congrFun (hdiff j) k
  rw [Pi.sub_apply, hzj, Pi.smul_apply, hw, smul_zero, sub_zero] at h
  exact h.symm

include hu hr ht in
/-- Combine the finitely many ray levels from a simultaneous eigenbasis. -/
theorem signedRay_matrix_kernel_of_semisimple
    (hss : ∀ i, IsSemisimple (Matrix.toLin' (M i)))
    (hmul : ∀ χ : rayMonoid m →* Fˣ,
      Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (χ a).val)) →
      Tendsto (fun a => (χ a).val) (signedRayFilter m) (𝓝 1) →
      ∃ n : Modulus K, Deeper m n ∧ ∀ a b : rayMonoid m, a.val ∈ rayMonoid n →
        b.val ∈ rayMonoid n → KernelRatio (allRows K) a.val b.val → χ a = χ b) :
    ∃ n : Modulus K, Deeper m n ∧ ∀ a b : rayMonoid m, a.val ∈ rayMonoid n →
      b.val ∈ rayMonoid n → KernelRatio (allRows K) a.val b.val → M a = M b := by
  let f := Matrix.toLinAlgEquiv'.toMonoidHom.comp M
  obtain ⟨B, hB⟩ := eigenbasis_of_isAlgClosed f (fun i j => (Commute.all i j).map f)
    (Pi.basisFun F J) hss
  have hb (j : J) : ∃ n : Modulus K, Deeper m n ∧ ∀ a b : rayMonoid m,
      a.val ∈ rayMonoid n → b.val ∈ rayMonoid n → KernelRatio (allRows K) a.val b.val →
      f a (B j) = f b (B j) := by
    obtain ⟨c, hc⟩ := hB j
    obtain ⟨χ, _, _, hχ, -, -, -, hfin, hlim⟩ := normalized_character M hu hr ht (B.ne_zero j) hc
    obtain ⟨n, hn, h⟩ := hmul χ hfin hlim
    refine ⟨n, hn, fun a b ha hb hker => ?_⟩
    rw [hc, hc, ← hχ, ← hχ, h a b ha hb hker]
  choose n hn he using hb
  obtain ⟨l, hl, hmem⟩ := eventually_signedRayFilter.mp
    (eventually_all.mpr (fun j => (hn j).eventually))
  refine ⟨l, hl, fun a b ha hb hker => Matrix.toLinAlgEquiv'.injective ?_⟩
  exact B.ext fun j => he j a b (hmem a ha j) (hmem b hb j) hker

#print axioms signedRay_matrix_semisimple
#print axioms signedRay_matrix_kernel_of_semisimple
end TorsionFields.Geometry.RankTest
