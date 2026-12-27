import Research.Geometry.CMInertia
import Research.Geometry.CMWeakNeutral
import Lib.Shimura.WeakNeron.ProperTorsion.AdditiveCriterion
import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterQuotient
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/PhysicalCMCompletedModel.
Use the proved abelian torsion degree directly, for any number field with a full order action. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory New New.Variety New.WeakNeron NumberField IsLocalRing
open scoped nonZeroDivisors

namespace TorsionFields.Geometry.CMModel

/-- Potential unramifiedness of the division towers at `v` gives an abelian scheme over a
complete DVR centred at `v`, with the specified generic fibre and full order action. -/
theorem completedModel_of_unramified_division {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
    {ι : Type} [Finite ι] (L : LineBundle C.left ι) (emb : L.IsProjEmbedding C.hom)
    {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (unram : ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) :
    ModelDescent.HasCompleteGoodModelAt X v := by
  obtain ⟨T, _, hs, G, _, π, _, _, conn, dim, finish, B, counts⟩ :=
    neutral_special_torsion_of_unramified_division hp L emb u dim rank hv unram
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  let κ := ResidueField V
  let f := specMap (residue V)
  let H := (Over.pullback f).obj G.Y
  have := hs.2.2.1
  have := G.qc
  have := G.sep
  have : IsSeparated H.hom := inferInstanceAs (IsSeparated (Limits.pullback.snd G.Y.hom f))
  have : QuasiCompact H.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd G.Y.hom f))
  have : GeometricallyConnected H.hom :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd G.Y.hom f))
  have char : (v.q : κ) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]
    apply comap_apply_lt_one_iff.mpr
    simpa using hv.valuation_q_lt_one
  have hpos : ringChar κ ≠ 0 := fun he ↦ v.one_lt_q.ne_zero
    (zero_dvd_iff.mp (he ▸ (CharP.cast_eq_zero_iff κ (ringChar κ) v.q).mp char))
  have : Fact (ringChar κ).Prime := ⟨(CharP.char_is_prime_or_zero κ _).resolve_right hpos⟩
  have d := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_hasPullback G.Y.hom f) dim
  obtain ⟨m, ⟨hm, S, ht, hc⟩, hBm⟩ := counts.exists_gt B
  have pos : 0 < S.card := by
    by_contra! zero
    have : m ≠ 0 := fun e ↦ hm (e ▸ Nat.cast_zero)
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at hc
    exact (pow_ne_zero _ this) (Nat.eq_zero_of_le_zero hc)
  exact finish (ProperTorsion.isProper_of_many_add_torsion ProperTorsion.cocharacterQuotient
    TorsionPolarization.abelianTorsionDegree κ (ringChar κ) H _ d m hm S ht
    (hc.trans_lt (Nat.mul_lt_mul_of_pos_right hBm pos)))

/-- The ideal periods and diagonal order action already imply potential good reduction
at every place. The fractional ideal need not be principal. -/
theorem completedModel_of_ideal_uniformisation {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [CMType E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {ι : Type} [Finite ι] (L : LineBundle X.left ι) (emb : L.IsProjEmbedding X.hom)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom)
    (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (u : Uniformisation ((Over.pullback (specMap K.val.toRingHom)).obj X) (InfinitePlace E × Unit → ℂ))
    (action : ∀ (a : 𝓞 E) z, u.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • u.expMap z)
    (lattice : ∀ w, w ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), w = fun j ↦ Φ j.1 a)
    (v : FinPlace K) : ModelDescent.HasCompleteGoodModelAt X v := by
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  have hv : IsPlaceOver (placeOver v) v := FinPlace.isPlaceOver_placeOver v
  have hp := isGroupBaseChange_counit (O := 𝓞 E) (A := X) (specMap K.val.toRingHom)
  exact completedModel_of_unramified_division hp _ (emb.of_isPullback hp.isPullback) u dim
    (by simp [Module.finrank_fintype_fun_eq_card]) hv
    (division_potentially_unramified (E := E) dim
      (fun m hm ↦ (division_galois_of_ideal_uniformisation hp u action I lattice dim Ω m hm).1) hv)

end TorsionFields.Geometry.CMModel
