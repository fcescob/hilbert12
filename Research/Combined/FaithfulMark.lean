import Research.Combined.WeberSeparation

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped Classical NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Write `𝓞 = m + x m`. Multiplication by an integral `a` shows that `ax` is
integral precisely when `a` belongs to `m`. -/
theorem exists_exactAnnihilator (m : Modulus K) :
    ∃ x : K, ∀ a ∈ (1 : Fractional K), a * x ∈ (1 : Fractional K) ↔
      a ∈ (m.finite : Fractional K) := by
  let I : Fractional K := m.finite
  have hI : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr m.finite_ne_bot
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq
    FractionalIdeal.coeIdeal_le_one hI hI
  have hmul {z : K} (hz : z ∈ (1 : Fractional K)) :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ z * I ≤ I := by
    have hz' := FractionalIdeal.spanSingleton_le_iff_mem.mpr hz
    calc
      _ ≤ 1 * I := by gcongr
      _ = I := one_mul _
  refine ⟨x, fun a ha => ⟨fun hax => ?_, fun h => ?_⟩⟩
  · apply FractionalIdeal.spanSingleton_le_iff_mem.mp
    calc
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ a *
          (I + FractionalIdeal.spanSingleton (𝓞 K)⁰ x * I) := by rw [hx, mul_one]
      _ ≤ I := by
        rw [mul_add, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
          ← FractionalIdeal.sup_eq_add]
        exact sup_le (hmul ha) (hmul hax)
  · rw [mul_comm]
    exact FractionalIdeal.spanSingleton_mul_le_iff.mp (le_add_self.trans_eq hx) a h

private lemma mark_principal_ray (hK : ImaginaryQuadratic K) {m : Modulus K}
    (A : PrimeTo m) {b : K} (hb : b ≠ 0)
    (hA : (A.val : Fractional K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ b)
    (hcong : b - 1 ∈ (m.finite : Fractional K)) : idealClass m A = 1 := by
  obtain ⟨c, hc, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hcong
  have hc' : algebraMap (𝓞 K) K (c + 1) = b := by rw [map_add, map_one, he, sub_add_cancel]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.subset_closure
  refine ⟨b, ?_, hA⟩
  rw [← hc', rayCongruentOne_algebraMap_iff]
  exact ⟨fun hz => hb (by rw [← hc', hz, map_zero]), by rwa [add_sub_cancel_right],
    fun v _ => (hK.2 v).elim⟩

variable [Algebra K ℂ]

/-- A homothety from the full integer lattice to an embedded ideal comes from
an element of the field and identifies the ideal with its principal span. -/
private lemma mark_homothety_generator {L M : PeriodPair} {I : Fractional K}
    (hL : FullIntegerLattice K L)
    (hM : (M.lattice : Set ℂ) = (algebraMap K ℂ) '' (I : Set K))
    {u : ℂ} (h : (M.lattice : Set ℂ) = (u * ·) '' (L.lattice : Set ℂ)) :
    ∃ v : K, algebraMap K ℂ v = u ∧ I = FractionalIdeal.spanSingleton (𝓞 K)⁰ v := by
  have hu : u ∈ (M.lattice : Set ℂ) := by
    rw [h, hL]
    exact ⟨_, ⟨1, rfl⟩, by simp⟩
  rw [hM] at hu
  obtain ⟨v, _, rfl⟩ := hu
  refine ⟨v, rfl, ?_⟩
  ext y
  have hy : y ∈ I ↔ algebraMap K ℂ y ∈ (M.lattice : Set ℂ) := by
    rw [hM]
    exact (algebraMap K ℂ).injective.mem_set_image.symm
  rw [hy, h, hL, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine ⟨a, (algebraMap K ℂ).injective ?_⟩
    rw [Algebra.smul_def, mul_comm, map_mul]
    exact ha
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    rw [Algebra.smul_def, mul_comm (algebraMap (𝓞 K) K a), map_mul]

/-- One ideal-torsion mark, together with `j`, detects the trivial ray class.
For the unit modulus the mark is integral, so no Weber value is required. -/
theorem exists_faithfulMark (hK : ImaginaryQuadratic K) (m : Modulus K) :
    ∃ x : K, (∀ a ∈ (m.finite : Fractional K), a * x ∈ (1 : Fractional K)) ∧
      ∀ (A : PrimeTo m) (L M : PeriodPair), FullIntegerLattice K L →
        IdealPeriods (1 / (A.val : Fractional K)) 1 M → jInvariant L = jInvariant M →
        (x ∉ (1 : Fractional K) → algebraMap K ℂ x ∉ M.lattice →
          weber L (algebraMap K ℂ x) = weber M (algebraMap K ℂ x)) → idealClass m A = 1 := by
  obtain ⟨x, hx⟩ := exists_exactAnnihilator m
  refine ⟨x, fun a ha => (hx a (FractionalIdeal.coeIdeal_le_one ha)).mpr ha, ?_⟩
  intro A L M hL hM hj hw
  have hA : (A.val : Fractional K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr A.property.1
  simp only [IdealPeriods, one_mul] at hM
  have memM (y : K) : algebraMap K ℂ y ∈ M.lattice ↔ y ∈ 1 / (A.val : Fractional K) := by
    change algebraMap K ℂ y ∈ (M.lattice : Set ℂ) ↔ _
    rw [hM]
    exact (algebraMap K ℂ).injective.mem_set_image
  have memL : algebraMap K ℂ x ∈ L.lattice ↔ x ∈ (1 : Fractional K) := by
    change algebraMap K ℂ x ∈ (L.lattice : Set ℂ) ↔ _
    rw [hL, FractionalIdeal.mem_one_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, (algebraMap K ℂ).injective ha⟩,
      fun ⟨a, ha⟩ => ⟨a, congrArg (algebraMap K ℂ) ha⟩⟩
  have pointed : ∃ u : ℂ, u ≠ 0 ∧ (M.lattice : Set ℂ) = (u * ·) '' (L.lattice : Set ℂ) ∧
      algebraMap K ℂ x - u * algebraMap K ℂ x ∈ M.lattice := by
    by_cases h : x ∈ (1 : Fractional K)
    · obtain ⟨u, hu, hs⟩ := j_separates L M hj
      have hle : (1 : Fractional K) ≤ 1 / (A.val : Fractional K) := by
        rw [FractionalIdeal.le_div_iff_mul_le hA, one_mul]
        exact FractionalIdeal.coeIdeal_le_one
      refine ⟨u, hu, hs, M.lattice.sub_mem ((memM x).mpr (hle h)) ?_⟩
      change _ ∈ (M.lattice : Set ℂ)
      rw [hs]
      exact ⟨_, memL.mpr h, rfl⟩
    · have hMoff : algebraMap K ℂ x ∉ M.lattice := by
        intro hm
        have hprod := (FractionalIdeal.mem_div_iff_of_ne_zero hA).mp ((memM x).mp hm)
        have hle : (A.val : Fractional K) ≤ (m.finite : Fractional K) := by
          intro a ha
          exact (hx a (FractionalIdeal.coeIdeal_le_one ha)).mp (by rw [mul_comm]; exact hprod a ha)
        have htop : m.finite = ⊤ :=
          (sup_eq_right.mpr ((FractionalIdeal.coeIdeal_le_coeIdeal K).mp hle)).symm.trans A.property.2
        apply h
        have h1 := FractionalIdeal.one_mem_one (P := K) (𝓞 K)⁰
        simpa only [one_mul] using (hx 1 h1).mpr (by rw [htop]; exact h1)
      exact weber_separates L M _ _ (mt memL.mp h) hMoff hj (hw h hMoff)
  obtain ⟨u, hu, hs, hm⟩ := pointed
  obtain ⟨v, rfl, hv⟩ := mark_homothety_generator hL hM hs
  have hv0 : v ≠ 0 := fun h => hu (by rw [h, map_zero])
  have hgen : (A.val : Fractional K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ v⁻¹ := by
    rw [← FractionalIdeal.spanSingleton_inv, ← hv, one_div, inv_inv]
  have hinv : v⁻¹ ∈ (A.val : Fractional K) := by
    rw [hgen]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  apply mark_principal_ray hK A (inv_ne_zero hv0) hgen
  have hint : v⁻¹ - 1 ∈ (1 : Fractional K) :=
    ((1 : Fractional K) : Submodule (𝓞 K) K).sub_mem
      (FractionalIdeal.coeIdeal_le_one hinv) (FractionalIdeal.one_mem_one _)
  apply (hx _ hint).mp
  have hdiff : x - v * x ∈ 1 / (A.val : Fractional K) :=
    (memM _).mp (by rwa [map_sub, map_mul])
  rw [show (v⁻¹ - 1) * x = (x - v * x) * v⁻¹ by
    rw [sub_mul, sub_mul, one_mul, mul_comm x, mul_right_comm v, mul_inv_cancel₀ hv0, one_mul]]
  exact (FractionalIdeal.mem_div_iff_of_ne_zero hA).mp hdiff _ hinv

end TorsionFields.Combined
