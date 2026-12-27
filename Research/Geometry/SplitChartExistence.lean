import Research.Geometry.SplitChartExistencePlaces
import Research.Geometry.SplitChart

/-! Pointed formal charts at split reductions of a finite-orbit point. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing Filter
open ReturnComparison Disk SplitPlaceTransport

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {g : Spec (.of ℤ_[p]) ⟶ Base K}

/-- Smoothness is needed only on the indicated open, not on the full model. -/
theorem formallySmooth_snd_of_mem (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    {y : (pullback Y.π g : Scheme.{0})} (hy : pullback.fst Y.π g y ∈ U) :
    ((pullback.snd Y.π g).stalkMap y).hom.FormallySmooth := by
  obtain ⟨x, hx⟩ := U.range_ι.ge hy
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.ι) (g := pullback.fst Y.π g) x y hx
  have : Smooth (pullback.snd U.ι (pullback.fst Y.π g) ≫ pullback.snd Y.π g) := by
    rw [← pullbackRightPullbackFstIso_hom_snd]
    infer_instance
  rw [← Scheme.Hom.mem_smoothLocus, ← hz, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

/-- A chart at a specified smooth reduction, with the *given* section as its
origin. The formal parameters are chosen in the ideal of that section. -/
theorem SplitChart.exists_of_smooth_reduction
    (hc : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩) (hn : norm v = p)
    {z : Spec (.of ℤ_[p]) ⟶ pullback Y.π g} (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (he : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ P.val)
    (hf : Y.act (primeId v) P = P)
    (hs : ((pullback.snd Y.π g).stalkMap (z (closedPoint ℤ_[p]))).hom.FormallySmooth) :
    ∃ (n : ℕ) (C : Y.SplitChart P ι v (Fin n)), C.g = g ∧
      C.z ≫ pullback.fst Y.π C.g = z ≫ pullback.fst Y.π g := by
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π g)
  obtain ⟨x, φ, hker, hx⟩ := exists_smoothAt_chart hz rfl hs
  exact ⟨_, ⟨g, hc, hn, z, hz, he, hf, φ, φ.pointEquiv_section ℤ_[p] hz rfl hker hx⟩, rfl, rfl⟩

/-- Starting with the extension in the original model, form the split base
change and take a pointed chart without altering its projection to the model. -/
theorem exists_splitChart_of_mem (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    {S : Spec (.of ℤ_[p]) ⟶ Y.X}
    (he : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ S = sp ι ≫ P.val)
    (hπ : S ≫ Y.π = sp (integerMap (ι.comp (algebraMap K D))))
    (hf : Y.act (primeId (center (ι.comp (algebraMap K D)))) P = P)
    (hS : S (closedPoint ℤ_[p]) ∈ U) :
    ∃ (n : ℕ) (C : Y.SplitChart P ι (center (ι.comp (algebraMap K D))) (Fin n)),
      C.z ≫ pullback.fst Y.π C.g = S := by
  let j := ι.comp (algebraMap K D)
  let g := sp (integerMap j)
  let z := pullback.lift S (𝟙 _) (hπ.trans (Category.id_comp g).symm)
  have hz : z ≫ pullback.snd Y.π g = 𝟙 _ := pullback.lift_snd ..
  have hzS : z ≫ pullback.fst Y.π g = S := pullback.lift_fst ..
  have hc : g (closedPoint ℤ_[p]) = ⟨(center j).asIdeal, inferInstance⟩ :=
    PrimeSpectrum.ext (comap_integerMap j)
  have hmem : pullback.fst Y.π g (z (closedPoint ℤ_[p])) ∈ U := by
    change (z ≫ pullback.fst Y.π g) (closedPoint ℤ_[p]) ∈ U
    rwa [hzS]
  obtain ⟨n, C, -, hC⟩ := SplitChart.exists_of_smooth_reduction (ι := ι) hc (norm_center j) hz
    (by rw [hzS]; exact he) hf (formallySmooth_snd_of_mem U hmem)
  exact ⟨n, C, hC.trans hzS⟩

variable [NumberField D]

/-- Uniformly for every embedding into `ℚ_[p]` at every sufficiently large
prime, the finite-orbit point has a split chart reducing in the given open. -/
theorem eventually_exists_splitChart (Y : Model K) (P : Y.Pt D)
    (hP : (Set.range fun a ↦ Y.act a P).Finite)
    (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)] (hU : P.val (closedPoint D) ∈ U) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ (n : ℕ) (C : Y.SplitChart P ι (center (ι.comp (algebraMap K D))) (Fin n)),
        pullback.fst Y.π C.g C.y ∈ U := by
  filter_upwards [Y.eventually_fixed_center P hP, Y.eventually_split_spreads P U hU]
    with p hf hs _ ι
  obtain ⟨S, he, hπ, hS⟩ := hs ι
  have hm := hS (Set.mem_range_self (closedPoint ℤ_[p]))
  obtain ⟨n, C, hC⟩ := exists_splitChart_of_mem U he hπ (hf ι) hm
  refine ⟨n, C, ?_⟩
  change (C.z ≫ pullback.fst Y.π C.g) (closedPoint ℤ_[p]) ∈ U
  rwa [hC]

#print axioms formallySmooth_snd_of_mem
#print axioms SplitChart.exists_of_smooth_reduction
#print axioms exists_splitChart_of_mem
#print axioms eventually_exists_splitChart
end TorsionFields.Geometry.Model
