import Research.Geometry.CMFieldDegree
import Research.Geometry.RealSeed
import Research.Geometry.RowMonomials

/-! Half-row orbits, their sharp exponential bound, and separation from the norm lattice. -/

noncomputable section
namespace TorsionFields.Geometry

open NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] {B : Row K} {g : ℕ}

theorem HalfRow.isHalf (hB : HalfRow B) : IsHalf (cc • ·) B := by
  simpa only [map_one, MulAut.one_apply] using hB 1

/-- The simultaneous pair equations are preserved even when conjugation is not central. -/
theorem HalfRow.smul (hB : HalfRow B) (a : Aut) : HalfRow (a • B) := by
  intro u τ
  simpa only [Set.mem_smul_set_iff_inv_smul_mem, MulAut.conj_apply, mul_inv_rev, inv_inv,
    mul_smul, smul_inv_smul] using hB (a⁻¹ * u) (a⁻¹ • τ)

theorem HalfRow.orbit_subset (hB : HalfRow B) :
    MulAction.orbit Aut B ⊆ {T | HalfRow T} := by
  rintro _ ⟨a, rfl⟩
  exact hB.smul a

/-- Complementation pairs the translates, for any number field with a half row. -/
theorem HalfRow.orbit_even (hB : HalfRow B) : Even (MulAction.orbit Aut B).ncard :=
  even_iff_two_dvd.mpr ⟨_, orbit_ncard_eq_twice (IsAlgClosed.lift : Emb K)
    hB.isHalf.compl_mem_orbit⟩

/-- All norm-lattice weights are constant. On a conjugate pair a half row instead
has sum one, which cannot be twice an integer. -/
theorem HalfRow.notMem_norm_lattice (hB : HalfRow B) :
    indicator B ∉ rowLattice {(Set.univ : Row K)} := by
  intro hn
  have he (i j : Emb K) : indicator B i = indicator B j := by
    generalize indicator B = n at hn ⊢
    induction hn using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨T, hT, a, rfl⟩ := h
      rw [Set.mem_singleton_iff.mp hT, Set.smul_set_univ]
      simp [indicator]
    | zero => rfl
    | add _ _ _ _ hm hn => rw [Pi.add_apply, Pi.add_apply, hm, hn]
    | smul _ _ _ hn => rw [Pi.smul_apply, Pi.smul_apply, hn]
  let τ : Emb K := IsAlgClosed.lift
  have hp := hB.isHalf.pair τ
  rw [he τ (cc • τ)] at hp
  omega

private theorem cc_involutive : Function.Involutive (fun i : Emb K => cc • i) :=
  fun i => by simp only [← mul_smul, cc_mul, one_smul]

/-- On a CM field the simultaneous pair equations reduce to the ordinary CM type equation. -/
theorem halfRow_iff_isHalf [IsCMField K] (B : Row K) : HalfRow B ↔ IsHalf (cc • ·) B := by
  refine ⟨HalfRow.isHalf, fun h a τ => ?_⟩
  change MulAut.conj a cc • τ ∈ B ↔ τ ∉ B
  rw [MulAut.conj_apply, mul_smul, mul_smul, cc_commute_of_isCMField, smul_inv_smul]
  exact h τ

theorem exists_halfRow (K : Type) [Field K] [NumberField K] [IsCMField K] :
    ∃ B : Row K, HalfRow B := by
  obtain ⟨B, hB⟩ := exists_half (cc_involutive (K := K)) cc_smul_ne_of_isTotallyComplex
  exact ⟨B, (halfRow_iff_isHalf B).mpr hB⟩

theorem ncard_halfRow [IsCMField K] (hd : Module.finrank ℚ K = 2 * g) :
    {B : Row K | HalfRow B}.ncard = 2 ^ g := by
  simp only [halfRow_iff_isHalf]
  exact ncard_isHalf cc_involutive cc_smul_ne_of_isTotallyComplex ((AlgHom.card ℚ K ℂ).trans hd)

theorem HalfRow.orbit_le (hB : HalfRow B) [IsCMField K] (hd : Module.finrank ℚ K = 2 * g) :
    (MulAction.orbit Aut B).ncard ≤ 2 ^ g :=
  (Set.ncard_le_ncard hB.orbit_subset).trans_eq (ncard_halfRow hd)

/-- A maximal orbit is precisely the full set of half rows. -/
theorem HalfRow.orbit_eq_iff (hB : HalfRow B) [IsCMField K] (hd : Module.finrank ℚ K = 2 * g) :
    MulAction.orbit Aut B = {T | HalfRow T} ↔ (MulAction.orbit Aut B).ncard = 2 ^ g := by
  constructor
  · intro h
    rw [h, ncard_halfRow hd]
  · intro h
    exact Set.eq_of_subset_of_ncard_le hB.orbit_subset ((ncard_halfRow hd).trans h.symm).le

/-- In every positive half-degree there is a CM field on which every type attains the bound. -/
theorem exists_exponential_cm {g : ℕ} (hg : 0 < g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K),
      Module.finrank ℚ K = 2 * g ∧ ∀ B : Row K, HalfRow B → (MulAction.orbit Aut B).ncard = 2 ^ g := by
  obtain ⟨F, _, _, _, _, hd, a, hpos, ha⟩ := exists_realSeed hg
  obtain ⟨K, _, _, hcm, _, hdeg, horbit⟩ := exists_cmField_of_independentRadicands hd hpos ha
  exact ⟨K, inferInstance, inferInstance, hcm, hdeg, horbit⟩

/-- The half rows on the example form one nonempty orbit, of size `2 ^ g`. -/
theorem exists_exponential_cm_transitive {g : ℕ} (hg : 0 < g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K),
      Module.finrank ℚ K = 2 * g ∧ (∃ B : Row K, HalfRow B) ∧
      ∀ B : Row K, HalfRow B → MulAction.orbit Aut B = {T | HalfRow T} ∧
        (MulAction.orbit Aut B).ncard = 2 ^ g := by
  obtain ⟨K, _, _, hcm, hd, horbit⟩ := exists_exponential_cm hg
  exact ⟨K, inferInstance, inferInstance, hcm, hd, exists_halfRow K, fun B hB =>
    ⟨(hB.orbit_eq_iff hd).mpr (horbit B hB), horbit B hB⟩⟩

#print axioms HalfRow.orbit_even
#print axioms HalfRow.notMem_norm_lattice
#print axioms exists_halfRow
#print axioms ncard_halfRow
#print axioms HalfRow.orbit_le
#print axioms HalfRow.orbit_eq_iff
#print axioms exists_exponential_cm
#print axioms exists_exponential_cm_transitive

end TorsionFields.Geometry
