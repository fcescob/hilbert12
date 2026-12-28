import Research.Combined.FaithfulMark
import Research.Combined.CMStatement
import Research.Combined.LatticeAction

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM IntermediateField
open scoped NumberField nonZeroDivisors

/-- The common singular modulus selects the same Weber slot in both charts. -/
private theorem weber_eq_of_branches {L M : PeriodPair} {z : ℂ}
    (hj : jInvariant L = jInvariant M) (hb : weberBranches L z = weberBranches M z) :
    weber L z = weber M z := by
  rw [weberBranches_eq_of_values, weberBranches_eq_of_values, hj] at hb
  unfold weberBranchesFromValues at hb
  split_ifs at hb
  · exact congrFun hb 1
  · exact congrFun hb 2
  · exact congrFun hb 0

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {hK : ImaginaryQuadratic K} {C : ClassFieldTheory K} {m : Modulus K}

/-- Even the unselected branches belong to the classical field for this lattice.
At the zero mark they are all switched off. -/
private theorem chartValue_mem_adjoin (hK : ImaginaryQuadratic K) (p : FramedMark m) (i : Fin 4) :
    chartValue hK p i ∈ adjoin K (cmValues m (cmFramedPeriod hK p)) := by
  have hf := cmFramedInput_flag hK p
  refine varyingPeriodValues_mem _ _ _ (hf.imp And.left And.left)
    (subset_adjoin K _ (Or.inl rfl)) (fun ht => ?_) i
  have hoff := (hf.resolve_left (fun h => zero_ne_one (h.1.symm.trans ht))).2
  refine subset_adjoin K _ (Or.inr ⟨_, ⟨hoff, ?_⟩, rfl⟩)
  intro a ha
  change algebraMap K ℂ (a : K) * algebraMap K ℂ (p.val.1 0) ∈
    ((cmFramedPeriod hK p).lattice : Set ℂ)
  rw [(cmFramedPeriod_spec hK p).2.2, ← map_mul]
  exact ⟨_, (cmFramedAdmissible_data m p).1.2 _
    (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ha), rfl⟩

namespace ChartLaw

private theorem point_mem (h : ChartLaw hK C m) (i : Fin 4)
    (P : (cmFramedPointModel hK.1 m).Points) :
    (cmFramedSpecializations hK m).value i P ∈ C.rayField m := by
  refine Quotient.inductionOn P (fun p => ?_)
  exact h.mem p i

private theorem values_le (h : ChartLaw hK C m) :
    adjoin K (cmFramedSpecializations hK m).values ≤ C.rayField m := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨⟨i, P⟩, rfl⟩
  exact h.point_mem i P

/-- Artin elements fixing the classical values fix the chart of an exact-annihilator
mark. Its translate then gives a pointed homothety and hence a ray generator. -/
private theorem trivial_class (h : ChartLaw hK C m) {L : PeriodPair}
    (hL : FullIntegerLattice K L) (a : PrimeTo m)
    (hfix : ∀ z : C.rayField m, (z : ℂ) ∈ adjoin K (cmValues m L) → C.artin m a z = z) :
    idealClass m a = 1 := by
  obtain ⟨x, hx, hfaithful⟩ := exists_faithfulMark hK m
  obtain ⟨p, hpx, hpI⟩ := exists_cmFramedRepresentative hK.1 m x 1 one_ne_zero hx
  have hpL : FullIntegerLattice K (cmFramedPeriod hK p) := by
    rw [FullIntegerLattice, (cmFramedPeriod_spec hK p).2.2, hpI]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hy
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨(b : K), (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨b, rfl⟩, rfl⟩
  obtain ⟨q, hqx, hqI, hq⟩ := exists_frame_translate hK p a
  have hact := ((cmFramedPointModel hK.1 m).action_spec a p q).mp hq
  have he (i : Fin 4) : chartValue hK p i = chartValue hK q i := by
    have hm := chartValue_mem_adjoin hK p i
    rw [cmValues_eq_of_lattice_eq m (hpL.lattice_eq hL)] at hm
    have hf := hfix ⟨_, h.mem p i⟩ hm
    exact (congrArg Subtype.val hf).symm.trans (h.action a p q hact i)
  have hj : jInvariant (cmFramedPeriod hK p) = jInvariant (cmFramedPeriod hK q) := he 0
  refine hfaithful a _ _ hpL ?_ hj ?_
  · simpa only [IdealPeriods, one_mul, hqI, hpI] using (cmFramedPeriod_spec hK q).2.2
  intro _ hoff
  have hpz : cmRepresentativeInput cmFramedSlots p 3 = algebraMap K ℂ x :=
    congrArg (algebraMap K ℂ) hpx
  have hqz : cmRepresentativeInput cmFramedSlots q 3 = algebraMap K ℂ x :=
    congrArg (algebraMap K ℂ) (hqx.trans hpx)
  have htq := ((cmFramedInput_flag hK q).resolve_left (fun hz => hoff (hqz ▸ hz.2))).1
  have htp : cmRepresentativeInput cmFramedSlots p 2 = cmRepresentativeInput cmFramedSlots q 2 :=
    congrArg (algebraMap K ℂ) (cmFramedTag_eq_of_acts a p q hact)
  apply weber_eq_of_branches hj
  funext i
  have hi := he i.succ
  simpa only [chartValue, varyingPeriodValues, Fin.cases_succ, htp, htq, hpz, hqz, one_mul] using hi

/-- The classical singular modulus and finite-ideal torsion values generate exactly
this ray field, independently of the basis of the integer lattice. -/
theorem exact_field (h : ChartLaw hK C m) (L : PeriodPair) (hL : FullIntegerLattice K L) :
    adjoin K (cmValues m L) = C.rayField m := by
  refine le_antisymm (le_trans (adjoin.mono K _ _
    (cmValues_subset_cmFramedSpecialization hK (cmFramedPointModel hK.1 m) L hL)) h.values_le) ?_
  have : FiniteDimensional K (C.rayField m) := (C.finiteAbelian m).1
  have : IsGalois K (C.rayField m) := (C.finiteAbelian m).2.1
  let E := (adjoin K (cmValues m L)).comap (C.rayField m).val
  intro z hz
  change (⟨z, hz⟩ : C.rayField m) ∈ E
  rw [← IsGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
  intro σ hσ
  obtain ⟨c, rfl⟩ := (C.artinEquiv m).surjective σ
  obtain ⟨a, rfl⟩ := idealClass_surjective_exact m c
  have ha := h.trivial_class hL a ((mem_fixingSubgroup_iff E _).mp hσ)
  rw [ha, map_one]
  rfl

/-- Descent of chart reciprocity to the arithmetic quotient, with generation
provided by the full integer lattice. -/
theorem contract (h : ChartLaw hK C m) : RayValueContract C m (cmFramedSpecializations hK m) := by
  obtain ⟨L, hL⟩ := fullIntegerLattice_exists_of_imaginaryQuadratic hK
  refine ⟨h.point_mem, le_antisymm h.values_le ?_, ?_⟩
  · rw [← h.exact_field L hL]
    exact adjoin.mono K _ _ (cmValues_subset_cmFramedSpecialization hK (cmFramedPointModel hK.1 m) L hL)
  intro a i P
  change Fin 4 at i
  refine Quotient.inductionOn P (fun p => ?_)
  obtain ⟨q, _, _, hq⟩ := exists_frame_translate hK p a
  change (C.artin m a ⟨chartValue hK p i, h.mem p i⟩ : ℂ) =
    (cmFramedSpecializations hK m).value i ((cmFramedPointModel hK.1 m).action a (Quotient.mk _ p))
  rw [hq]
  exact h.action a p q (((cmFramedPointModel hK.1 m).action_spec a p q).mp hq) i

theorem benchmark (h : ∀ m : Modulus K, ChartLaw hK C m) :
    ImaginaryQuadraticBenchmark C (cmFramedSpecializations hK) := by
  obtain ⟨L, hL⟩ := fullIntegerLattice_exists_of_imaginaryQuadratic hK
  exact imaginaryQuadraticBenchmark_cmFramed hK (cmFramedPointModel hK.1) C L hL
    (fun m => (h m).exact_field L hL)

end ChartLaw
end TorsionFields.Combined
