import Research.Geometry.WeiCyclotomic
import Research.Geometry.DiagonalKernelRay

noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField Filter GlobalClassFieldTheory.Reciprocity

section Extension
variable {F : Type} [Field F] [NumberField F]

/-- The finite components of the extended idèle depend only on the finite components
of the original idèle. -/
theorem extension_finite_eq (K : Type) [Field K] [NumberField K] [Algebra F K]
    [FiniteDimensional F K] {s t : IdeleGroup F} (h : s.2 = t.2) :
    (IdeleGroup.extension F K s).2 = (IdeleGroup.extension F K t).2 := by
  apply RestrictedProduct.ext
  intro w
  change IdeleGroup.finiteComponent w (IdeleGroup.extension F K s) =
    IdeleGroup.finiteComponent w (IdeleGroup.extension F K t)
  rw [IdeleGroup.extension_finiteComponent, IdeleGroup.extension_finiteComponent,
    IdeleGroup.finiteComponent_apply, IdeleGroup.finiteComponent_apply, h]

variable {K : Type} [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]

/-- Extension on finite components is a restricted product along the finite-to-one
map of places. Each completion map takes local units to local units. -/
private theorem continuous_extension_finite :
    Continuous (fun s : IdeleGroup F ↦ (IdeleGroup.extension F K s).2) := by
  let f : Place K → Place F := finitePlaceBelow
  have hf : Tendsto f cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton fun v ↦ finite_finitePlaceBelow_fibre (L := K) v
  let φ (w : Place K) := Units.map (finitePlaceAdicCompletionMap F K (f w) ⟨w, rfl⟩).toMonoidHom
  let U (L : Type) [Field L] [NumberField L] (v : Place L) : Set (v.adicCompletion L)ˣ :=
    (v.adicCompletionIntegers L).units
  have hφ : ∀ᶠ w in cofinite, Set.MapsTo (φ w) (U F (f w)) (U K w) := by
    refine Eventually.of_forall fun w x hx ↦ (FiniteIdeleGroup.localOrder_eq_zero_iff w _).mp ?_
    refine (localOrder_finitePlaceAdicCompletionMap F K (f w) ⟨w, rfl⟩ x).trans ?_
    rw [(FiniteIdeleGroup.localOrder_eq_zero_iff (f w) x).mpr hx, mul_zero]
  have hc (w : Place K) : Continuous (φ w) :=
    Units.continuous_map (finitePlaceAdicCompletionMap_continuous F K (f w) ⟨w, rfl⟩)
  let g := RestrictedProduct.mapAlong (A₁ := U F) (A₂ := U K)
    (fun v : Place F ↦ (v.adicCompletion F)ˣ) (fun w : Place K ↦ (w.adicCompletion K)ˣ)
    f hf (fun w ↦ φ w) hφ
  have hg : Continuous g := RestrictedProduct.mapAlong_continuous
    (A₁ := U F) (A₂ := U K) _ _ f hf (fun w ↦ φ w) hφ hc
  have he : (fun s : IdeleGroup F ↦ (IdeleGroup.extension F K s).2) = g ∘ Prod.snd := by
    funext s
    exact RestrictedProduct.ext _ _ (IdeleGroup.extension_finiteComponent F K s)
  rw [he]
  exact hg.comp continuous_snd

end Extension

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K]

theorem transfer_eq_of_finite_eq {s t : IdeleGroup (Plus K)} (h : s.2 = t.2) :
    transfer K s = transfer K t := by
  rw [transfer, MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact recK_eq_of_finite_eq (extension_finite_eq K (s := s) (t := t) h)

private theorem continuous_transfer : Continuous (transfer K) := by
  have hrec : Continuous (recK K) := (infiniteGlobalArtinMonoidHom K (KAb K)).continuous.inv
  have he : ⇑(transfer K) = fun s ↦ recK K (1, (IdeleGroup.extension (Plus K) K s).2) := by
    funext s
    exact recK_eq_of_finite_eq (t := IdeleGroup.extension (Plus K) K s) rfl
  rw [he]
  exact hrec.comp (continuous_const.prodMk continuous_extension_finite)

/-- The transfer kernel is closed and contains both principal idèles and all
archimedean idèles, so signed ray approximation detects membership in it. -/
theorem ker_recK_le_ker_transfer : (recK (Plus K)).ker ≤ (transfer K).ker := by
  have hp : IdeleGroup.principalSubgroup (Plus K) ≤ (transfer K).ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, transfer, MonoidHom.comp_apply, IdeleGroup.extension_principalIdele]
    exact inv_eq_one.mpr (infiniteGlobalArtinMonoidHom_principalIdele _)
  have hi (s : IdeleGroup (Plus K)) (h : s.2 = 1) : s ∈ (transfer K).ker :=
    (transfer_eq_of_finite_eq K (s := s) (t := 1) h).trans (map_one _)
  have hc : IsClosed ((transfer K).ker : Set (IdeleGroup (Plus K))) :=
    isClosed_eq (continuous_transfer K) continuous_const
  intro s hs
  apply (recK_mem_fixingSubgroup_iff _ hp hi hc s).mp
  rw [MonoidHom.mem_ker] at hs
  rw [hs]
  exact Subgroup.one_mem _

/-- Transfer descends through reciprocity on the full maximal abelian group of `K⁺`. -/
theorem exists_transfer :
    ∃ V : Gal(KAb (Plus K)/Plus K) →* Gal(KAb K/K),
      ∀ s : IdeleGroup (Plus K), V (recK (Plus K) s) = transfer K s := by
  exact ⟨MonoidHom.liftOfSurjective (recK (Plus K)) recK_surjective
    ⟨transfer K, ker_recK_le_ker_transfer K⟩, fun _ ↦ MonoidHom.liftOfRightInverse_comp_apply ..⟩

#print axioms extension_finite_eq
#print axioms transfer_eq_of_finite_eq
#print axioms ker_recK_le_ker_transfer
#print axioms exists_transfer

end TorsionFields.Geometry.Wei
