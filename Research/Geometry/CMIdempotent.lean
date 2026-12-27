import Lib.Shimura.ArcExtension
import New.Derivatives.Vacuum.IdempotentKernel
import Research.Geometry.CMIdempotentSplit
import Research.Geometry.CMPeriodRetraction
import Research.Geometry.CMThetaAlgebraic

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety

namespace TorsionFields.Geometry.CMModel

/- Adapted from AxiomMath/erh-totally-real, `New/Derivatives/Vacuum/BottomCMModelConstruction.lean`.
Here the extension and induced CM type are arbitrary, and the period coordinates are unscaled. -/
private theorem algebraize_period_idempotent {V I : Type} [FinComplexSpace V] [Finite I]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] (u : Uniformisation A V)
    {N : LineBundle A.left I} (hN : N.IsProjEmbedding A.hom) (hpar : N.picClass.ParallelogramLaw)
    (p : V →L[ℂ] V) (hp : ∀ x, p (p x) = p x) (hL : ∀ x ∈ u.lattice, p x ∈ u.lattice) :
    ∃ ε : A ⟶ A, IsAdditive ε ∧ ε ≫ ε = ε ∧ ∀ z, u.expMap z ≫ ε = u.expMap (p z) := by
  obtain ⟨ε, ⟨add, he⟩, unique⟩ :=
    ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap u u p hL hN hpar hN hpar
  exact ⟨ε, add, unique (ε ≫ ε) ⟨inferInstance, fun z ↦ by rw [← Category.assoc, he, he, hp]⟩, he⟩

/-- For an induced CM type, split the abelian variety uniformised by the maximal order
of the extension to obtain the one uniformised by the maximal order of the base. -/
theorem exists_integer_uniformisation_of_extension (E F : Type) [Field E] [CMType E]
    [Field F] [CMType F] [Algebra E F]
    (h : ∀ w : InfinitePlace F, ∃ v : InfinitePlace E, (Φ w).comp (algebraMap E F) = Φ v)
    {I : Type} [Finite I] (A : Over (Spec (of ℂ))) [IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    (N : LineBundle A.left I) (hN : N.IsProjEmbedding A.hom) (hpar : N.picClass.ParallelogramLaw)
    (u : Uniformisation A (InfinitePlace F × Unit → ℂ))
    (action : ∀ (a : 𝓞 F) z, u.expMap (fun w ↦ Φ w.1 (a : F) * z w) = a • u.expMap z)
    (lattice : ∀ z, z ∈ u.lattice ↔ ∃ a : 𝓞 F, z = fun w ↦ Φ w.1 (a : F)) :
    ∃ (B : Over (Spec (of ℂ))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B)
      (M : LineBundle B.left I) (v : Uniformisation B (InfinitePlace E × Unit → ℂ)),
      M.IsProjEmbedding B.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) B.hom ∧
      (∀ (a : 𝓞 E) z, v.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • v.expMap z) ∧
      ∀ z, z ∈ v.lattice ↔ ∃ a : 𝓞 E, z = fun w ↦ Φ w.1 (a : E) := by
  obtain ⟨j, r, hrj, hj, hr, hja, hra⟩ := exists_period_retraction E F h
  have mem (z) : j z ∈ u.lattice ↔ ∃ a : 𝓞 E, z = fun w ↦ Φ w.1 (a : E) := by
    rw [lattice]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hr a
      exact ⟨b, (hrj z).symm.trans ((congrArg r ha).trans hb)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨algebraMap (𝓞 E) (𝓞 F) a, hj a⟩
  let p := j.comp r
  have hpp (w) : p (p w) = p w := congrArg j (hrj (r w))
  have hL (w) (hw : w ∈ u.lattice) : p w ∈ u.lattice := by
    obtain ⟨a, rfl⟩ := (lattice w).mp hw
    exact (mem _).mpr (hr a)
  obtain ⟨ε, hεadd, hεε, hε⟩ := algebraize_period_idempotent u hN hpar p hpp hL
  let _ : ModuleObj (𝓞 E) A :=
    { homModule := fun S ↦ Module.compHom (S ⟶ A) (algebraMap (𝓞 E) (𝓞 F))
      comp_smul := fun f a x ↦ ModuleObj.comp_smul f (algebraMap (𝓞 E) (𝓞 F) a) x }
  let act (a : 𝓞 E) (z : InfinitePlace F × Unit → ℂ) :=
    fun w : InfinitePlace F × Unit ↦ Φ w.1 (algebraMap E F (a : E)) * z w
  have hact (a : 𝓞 E) (z) : u.expMap (act a z) = a • u.expMap z :=
    action (algebraMap (𝓞 E) (𝓞 F) a) z
  have comm (a : 𝓞 E) (z) : p (act a z) = act a (p z) :=
    (congrArg j (hra a z)).trans (hja a (r z))
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  have : IsLinear (R := 𝓞 E) ε := by
    refine ⟨fun a ↦ sep.hom_ext fun w ↦ ?_⟩
    rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← hact, hε,
      comm, hact, ModuleObj.comp_smul, hε]
  obtain ⟨B, hB, hO, i, ρ, hi, hlin, hρlin, hρi, hiρ⟩ :=
    exists_idempotentKernel_linear (R := 𝓞 E) ε hεε
  obtain ⟨hM, hMpar, dim, v, hv, hl⟩ := uniformisation_of_split_periods u hN hpar j r hrj i ρ hiρ
    (fun w ↦ by rw [hρi]; exact hε w)
  refine ⟨B, hB, hO, N.pull i.left, v, hM, hMpar, ?_, ?_, fun z ↦ (hl z).trans (mem z)⟩
  · simpa using dim
  · intro a z
    rw [hv, hv, hja]
    change u.expMap (act a (j z)) ≫ ρ = _
    rw [hact, IsLinear.smul_comp]

#print axioms exists_integer_uniformisation_of_extension

end TorsionFields.Geometry.CMModel
