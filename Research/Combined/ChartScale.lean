import Research.Combined.CMStatement
import Research.Combined.NormalizeCurve

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {m : Modulus K}

private lemma scaled_framed_lattice (hK : ImaginaryQuadratic K) (p : FramedMark m)
    {s : ℂ} {L : PeriodPair} (hL : IdealPeriods (p.val.2 0) s L) :
    (s * ·) '' ((cmFramedPeriod hK p).lattice : Set ℂ) = (L.lattice : Set ℂ) := by
  rw [(cmFramedPeriod_spec hK p).2.2, Set.image_image, hL]

/-- Scaling the differential and the marked point together preserves the full chart. -/
lemma chart_scaled (hK : ImaginaryQuadratic K) (p : FramedMark m)
    {s : ℂ} (hs : s ≠ 0) {L : PeriodPair} (hL : IdealPeriods (p.val.2 0) s L) :
    chartValue hK p = varyingPeriodValues L (algebraMap K ℂ (p.val.1 3))
      (s * algebraMap K ℂ (p.val.1 0)) := by
  exact (varyingPeriodValues_homothety (cmFramedPeriod hK p) L s hs
    (scaled_framed_lattice hK p hL) _ (algebraMap K ℂ (p.val.1 0)) _
    (by rw [sub_self]; exact L.lattice.zero_mem)).symm

lemma scaled_mark_mem_iff (p : FramedMark m) {s : ℂ} (hs : s ≠ 0)
    {L : PeriodPair} (hL : IdealPeriods (p.val.2 0) s L) :
    s * algebraMap K ℂ (p.val.1 0) ∈ L.lattice ↔ p.val.1 0 ∈ p.val.2 0 := by
  change _ ∈ (L.lattice : Set ℂ) ↔ _
  rw [hL]
  have hi : Function.Injective (fun x : K => s * algebraMap K ℂ x) :=
    fun _ _ h => (algebraMap K ℂ).injective (mul_left_cancel₀ hs h)
  exact hi.mem_set_image

private lemma framed_mark_torsion (hK : ImaginaryQuadratic K) (p : FramedMark m)
    (hx : p.val.1 0 ∉ p.val.2 0) :
    algebraMap K ℂ (p.val.1 0) ∈ nonzeroIdealTorsion m (cmFramedPeriod hK p) := by
  have hlat := (cmFramedPeriod_spec hK p).2.2
  refine ⟨?_, fun a ha => ?_⟩
  · change _ ∉ ((cmFramedPeriod hK p).lattice : Set ℂ)
    rw [hlat, (algebraMap K ℂ).injective.mem_set_image]
    exact hx
  · change _ ∈ ((cmFramedPeriod hK p).lattice : Set ℂ)
    rw [hlat]
    exact ⟨_, (cmFramedAdmissible_data m p).1.2 (a : K)
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ha), map_mul _ _ _⟩

/-- At the identity the totalized function is zero; only off the lattice do
we use the affine division-point equation. -/
lemma scaled_mark_algebraic (hK : ImaginaryQuadratic K) (p : FramedMark m)
    {s : ℂ} (hs : s ≠ 0) {L : PeriodPair} (hL : IdealPeriods (p.val.2 0) s L)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    IsAlgebraic ℚ (L.weierstrassP (s * algebraMap K ℂ (p.val.1 0))) := by
  have hm := scaled_mark_mem_iff p hs hL
  rcases (cmFramedAdmissible_data m p).2.2 with ⟨_, hx⟩ | ⟨_, hx⟩
  · have he : L.weierstrassP (s * algebraMap K ℂ (p.val.1 0)) = 0 :=
      L.weierstrassP_coe ⟨_, hm.mpr hx⟩
    rw [he]
    exact isAlgebraic_zero
  · refine algebraic_torsion h₂ h₃ _ _ (idealTorsionLevel_pos m.finite m.finite_ne_bot)
      ?_ (mt hm.mp hx)
    change _ ∈ (L.lattice : Set ℂ)
    rw [← scaled_framed_lattice hK p hL, mul_left_comm _ s]
    exact ⟨_, natCast_mul_mem_lattice_of_idealTorsion (framed_mark_torsion hK p hx) dvd_rfl, rfl⟩

/-- All four chart values are algebraic, including the zero-flag chart for
which the three affine reads vanish. -/
lemma chart_algebraic (hK : ImaginaryQuadratic K) (p : FramedMark m) (i : Fin 4) :
    IsAlgebraic ℚ (chartValue hK p i) := by
  have hL : IdealPeriods (p.val.2 0) 1 (cmFramedPeriod hK p) := by
    simpa only [IdealPeriods, one_mul] using (cmFramedPeriod_spec hK p).2.2
  have hj := ideal_j_algebraic hK (cmFramedAdmissible_data m p).1.1 hL
  change IsAlgebraic ℚ (varyingPeriodValues (cmFramedPeriod hK p)
    (algebraMap K ℂ (p.val.1 3)) (algebraMap K ℂ (p.val.1 0)) i)
  rcases (cmFramedAdmissible_data m p).2.2 with ⟨ht, _⟩ | ⟨ht, hx⟩
  · rw [ht, map_zero]
    refine Fin.cases hj (fun b => ?_) i
    simp only [varyingPeriodValues, Fin.cases_succ, zero_mul]
    exact isAlgebraic_zero
  · rw [ht, map_one]
    have hw := weber_isAlgebraic_rat_of_isAlgebraic_j (framed_mark_torsion hK p hx) hj
    exact mem_algebraicClosure_iff.mp (varyingPeriodValues_mem _ _ _ (Or.inr rfl)
      (mem_algebraicClosure_iff.mpr hj) (fun _ => mem_algebraicClosure_iff.mpr hw) i)

end TorsionFields.Combined
