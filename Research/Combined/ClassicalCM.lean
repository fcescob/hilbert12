import Research.Combined.ChartExact
import Research.Combined.ChartScale
import Research.Combined.ScaledFrob
import Research.Combined.AbsoluteAction

/-! From the local norm calculation to the two classical theorems of complex multiplication.
The ordinary, square and cube Weber expressions are transported simultaneously. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Hilbert12.CM IntermediateField
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem chart_reduction (hK : ImaginaryQuadratic K) (m : Modulus K) : ChartReduction hK m := by
  intro p
  have hI := (cmFramedAdmissible_data _ p).1.1
  have hl : IdealPeriods (p.val.2 0) 1 (cmFramedPeriod hK p) := by
    simpa [IdealPeriods] using (cmFramedPeriod_spec hK p).2.2
  obtain ⟨s,hs,L,hL,h₂,h₃,_⟩ := ideal_normalization hK hI hl
  obtain ⟨N,hN⟩ := scaled_frobenius hK hI hs hL h₂ h₃ _ (scaled_mark_algebraic hK p hs hL h₂ h₃)
  refine ⟨N,fun P hp hb q hq hA V hv => ?_⟩
  let M := scalePeriodPair (cmFramedPeriod hK q) s hs
  have hM : IdealPeriods (q.val.2 0) s M := by
    rw [IdealPeriods,lattice_scalePeriodPair,(cmFramedPeriod_spec hK q).2.2,Set.image_image]
  obtain ⟨hj,hw⟩ := hN _ M V hp hb (hA ▸ hM) hv
  have hact : (cmFramedPointProgram K).Acts m P p q := by
    refine (cmFramedActs_iff m P p q).mpr ⟨1,one_ne_zero,?_,?_⟩
    · have hne := FractionalIdeal.coeIdeal_ne_zero (K := K) |>.mpr P.property.1
      rw [hA, mul_div_cancel₀ _ hne, FractionalIdeal.spanSingleton_one,one_mul]
    · rw [hq, one_mul, sub_self]
      exact (q.val.2 0 : Submodule (𝓞 K) K).zero_mem
  have he := cmFramedTag_eq_of_acts P p q hact
  intro i
  rw [chart_scaled hK p hs hL,chart_scaled hK q hs hM,he,hq]
  refine Fin.cases hj (fun j => ?_) i
  simp only [varyingPeriodValues,Fin.cases_succ]
  rcases (cmFramedAdmissible_data _ q).2.2 with ⟨h0,_⟩ | ⟨h1,ho⟩
  · simp [h0,zero_pow hp.ne_zero]
  · have hm := (scaled_mark_mem_iff q hs hM).not.mpr ho
    rw [hq] at hm
    simpa only [h1,map_one,one_mul] using hw hm j

/-- The arithmetic ideal action tracks the actual complex coordinates, not only
an isomorphic copy of the field they generate. -/
theorem chart_law (hK : ImaginaryQuadratic K) (C : ClassFieldTheory K) (m : Modulus K) :
    ChartLaw hK C m := by
  let M := cmFramedPointModel hK.1 m
  have : Finite M.Points := M.finite
  obtain ⟨ρ,hρ⟩ := exists_frame_ray_action hK m
  let f (i : Fin 4) (q : M.Points) : ℂ := (cmFramedSpecializations hK m).value i q
  have h (i : Fin 4) : ∃ w : ∀ q, f i q ∈ C.rayField m, ∀ (A : PrimeTo m) (q : M.Points),
      (C.artin m A ⟨f i q,w q⟩ : ℂ) = f i (ρ (idealClass m A) q) := by
    apply absolute_action C m ρ (f i)
    · intro q
      exact Quotient.inductionOn q fun p => chart_algebraic hK p i
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      obtain ⟨N,hN⟩ := chart_reduction hK m p
      refine ⟨N,fun P hp hb V hV => ?_⟩
      obtain ⟨r,hx,hJ,hr⟩ := exists_frame_translate hK p P
      rw [hρ P,hr]
      exact hN P hp hb r hx hJ V hV i
  choose w hw using h
  refine ⟨fun p i => w i (Quotient.mk _ p),fun A p q hp i => ?_⟩
  have e := hw i A (Quotient.mk _ p)
  rw [hρ A,(M.action_spec A p q).mpr hp] at e
  exact e

theorem classical_cm (hK : ImaginaryQuadratic K) (C : ClassFieldTheory K) :
    (∀ m : Modulus K, RayValueContract C m (cmFramedSpecializations hK m)) ∧
    ImaginaryQuadraticBenchmark C (cmFramedSpecializations hK) :=
  ⟨fun m => (chart_law hK C m).contract,ChartLaw.benchmark (chart_law hK C)⟩

/-- At the unit ideal the right hand side is the Hilbert class field. For every other
ideal this is the literal Weber function on the ideal torsion of the full lattice. -/
theorem j_weber_ray (hK : ImaginaryQuadratic K) (m : Modulus K) (L : PeriodPair)
    (hL : FullIntegerLattice K L) :
    adjoin K (cmValues m L) = ray m :=
  (chart_law hK (cft K) m).exact_field L hL

#print axioms j_weber_ray
#print axioms classical_cm
end TorsionFields.Combined
