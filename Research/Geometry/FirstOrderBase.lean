import Research.Geometry.Anchor
import Research.Geometry.FirstOrderBaseChange

/-! First-order convergence is independent of the frame and of the number
field of definition. Each prolongation gives a topological embedding of
completions, so convergence both ascends and descends. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open NumberField Hilbert12 Filter Topology Module DiagonalKernel

variable {K D E : Type} [Field K] [NumberField K] [Field D] [Field E]
  {J : Type} [DecidableEq J]

section Places
variable [NumberField D] [NumberField E] [Algebra D E]

private lemma exists_prolongation (w : Place D) : ∃ W : Place E, finitePlaceBelow W = w := by
  have hk : RingHom.ker (algebraMap (𝓞 D) (𝓞 E)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 E) w.asIdeal (hk.le.trans bot_le)
  have hn : Q ≠ ⊥ := by
    rintro rfl
    exact w.ne_bot (h.symm.trans hk)
  exact ⟨⟨Q, hQ, hn⟩, IsDedekindDomain.HeightOneSpectrum.ext h⟩

/-- The extension map is linear over the lower completion, with
one-dimensional domain. Its normalization need not be isometric. -/
private lemma inducing_completionMap (w : Place D) (W : {W : Place E // finitePlaceBelow W = w}) :
    IsInducing (finitePlaceAdicCompletionMap D E w W) := by
  let F := w.adicCompletion D
  let L := W.val.adicCompletion E
  let e := finitePlaceAdicCompletionMap D E w W
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))
  let : Algebra F L := e.toAlgebra
  have : ContinuousSMul F L :=
    continuousSMul_of_algebraMap F L (finitePlaceAdicCompletionMap_continuous D E w W)
  exact (LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap F L)
    (LinearMap.ker_eq_bot.mpr e.injective)).isInducing

private lemma tendsto_completion_iff {I : Type} {l : Filter I} (M : I → Matrix J J D)
    (w : Place D) (W : Place E) (hw : finitePlaceBelow W = w) :
    Tendsto (fun b => ((M b).map (algebraMap D E)).map (algebraMap E (W.adicCompletion E))) l (𝓝 1) ↔
    Tendsto (fun b => (M b).map (algebraMap D (w.adicCompletion D))) l (𝓝 1) := by
  let e := finitePlaceAdicCompletionMap D E w ⟨W, hw⟩
  have hi : IsInducing e := inducing_completionMap w ⟨W, hw⟩
  have he (x : D) : e (algebraMap D (w.adicCompletion D) x) =
      algebraMap E (W.adicCompletion E) (algebraMap D E x) :=
    finitePlaceAdicCompletionMap_coe D E w ⟨W, hw⟩ x
  refine Iff.trans tendsto_pi_nhds (Iff.trans (forall_congr' fun j => ?_) tendsto_pi_nhds.symm)
  refine Iff.trans tendsto_pi_nhds (Iff.trans (forall_congr' fun k => ?_) tendsto_pi_nhds.symm)
  have h1 : e ((1 : Matrix J J (w.adicCompletion D)) j k) =
      (1 : Matrix J J (W.adicCompletion E)) j k := by
    rw [Matrix.one_apply, Matrix.one_apply]; split <;> simp
  rw [hi.tendsto_nhds_iff]
  simp only [Function.comp_def, Matrix.map_apply, he, h1]

private lemma tendsto_above_iff {I : Type} {l : Filter I} (M : I → Matrix J J D) (ℓ : Place ℚ) :
    (∀ W : Above E ℓ, Tendsto (fun b => ((M b).map (algebraMap D E)).map
      (algebraMap E (W.val.adicCompletion E))) l (𝓝 1)) ↔
    ∀ w : Above D ℓ, Tendsto (fun b => (M b).map (algebraMap D (w.val.adicCompletion D))) l (𝓝 1) := by
  constructor
  · intro h w
    obtain ⟨W, hw⟩ := exists_prolongation (E := E) w.val
    have hW : finitePlaceBelow (K := ℚ) W = ℓ := by
      rw [← finitePlaceBelow_finitePlaceBelow (M := D), hw, w.property]
    exact (tendsto_completion_iff M w.val W hw).mp (h ⟨W, hW⟩)
  · intro h W
    let w : Above D ℓ := ⟨finitePlaceBelow W.val, (finitePlaceBelow_finitePlaceBelow W.val).trans W.property⟩
    exact (tendsto_completion_iff M w.val W.val rfl).mpr (h w)

end Places

variable [Algebra K D] [Algebra K E] {Y : Model K} {P : Y.Pt D}
  {ℓ : Place ℚ} {A : Level K → Id K} [Fintype J]

/-- Transport the return filter without choosing any operators at indices
where `A` does not fix the point. -/
theorem map_onReturns (Y : Model K) (P : Y.Pt D) (i : D →ₐ[K] E) (A : Level K → Id K) :
    map (Y.changeReturn P i) (Y.onReturns P A) = Y.onReturns (Y.change i P) A := by
  apply Filter.ext
  intro U
  change (∀ᶠ a in map (Y.changeReturn P i) (Y.onReturns P A), a ∈ U) ↔
    ∀ᶠ a in Y.onReturns (Y.change i P) A, a ∈ U
  rw [eventually_map, eventually_onReturns_iff, eventually_onReturns_iff]
  exact ⟨fun h => h.mono fun _ ha hb => ha ((Y.returnSubmonoid_change P i).le hb),
    fun h => h.mono fun _ ha hb => ha ((Y.returnSubmonoid_change P i).ge hb)⟩

/-- Rectangular change-of-frame matrices suffice: no identification between
the two finite index types is needed. -/
theorem tendsto_tangentMatrix_basis {F : Type} [Field F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {ι : D →+* F} {l : Filter (Y.returnSubmonoid P)}
    {J' : Type} [Fintype J'] [DecidableEq J'] {C : Basis J' D (Y.TangentSpace P)}
    (B : Basis J D (Y.TangentSpace P))
    (h : Tendsto (fun a => (Y.tangentMatrix P C a).map ι) l (𝓝 1)) :
    Tendsto (fun a => (Y.tangentMatrix P B a).map ι) l (𝓝 1) := by
  let f (M : Matrix J' J' F) := (LinearMap.toMatrix C B LinearMap.id).map ι * M *
    (LinearMap.toMatrix B C LinearMap.id).map ι
  have hc : Continuous f := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have he (a : Y.returnSubmonoid P) : f ((Y.tangentMatrix P C a).map ι) =
      (Y.tangentMatrix P B a).map ι := by
    unfold f
    rw [← Matrix.map_mul, ← Matrix.map_mul, tangentMatrix_apply, tangentMatrix_apply,
      ← LinearMap.toMatrix_comp, LinearMap.id_comp, ← LinearMap.toMatrix_comp, LinearMap.comp_id]
  have h1 : f 1 = 1 := by
    simpa only [map_one, Matrix.map_one ι (map_zero ι) (map_one ι)] using he 1
  have ht := (hc.tendsto 1).comp h
  rw [h1] at ht
  exact ht.congr he

variable [NumberField D]

/-- Convergence at every place in the block in any chosen frame. -/
theorem FirstOrder.tendsto (h : Y.FirstOrder P ℓ A) (B : Basis J D (Y.TangentSpace P)) (w : Above D ℓ) :
    Tendsto (fun a => (Y.tangentMatrix P B a).map (algebraMap D (w.val.adicCompletion D)))
      (Y.onReturns P A) (𝓝 1) := by
  obtain ⟨_, _, _, _, hc⟩ := h.2
  exact tendsto_tangentMatrix_basis B (hc w)

variable [NumberField E]

theorem tendsto_tangentMatrix_change_iff (Y : Model K) (P : Y.Pt D) (i : D →ₐ[K] E)
    (B : Basis J D (Y.TangentSpace P)) :
    (∀ W : Above E ℓ, Tendsto (fun a => (Y.tangentMatrix (Y.change i P)
      (Y.tangentBasisChange P i B) a).map (algebraMap E (W.val.adicCompletion E)))
        (Y.onReturns (Y.change i P) A) (𝓝 1)) ↔
    ∀ w : Above D ℓ, Tendsto (fun a => (Y.tangentMatrix P B a).map
      (algebraMap D (w.val.adicCompletion D))) (Y.onReturns P A) (𝓝 1) := by
  let : Algebra D E := i.toRingHom.toAlgebra
  simp only [← Y.map_onReturns P i A, tendsto_map'_iff, Function.comp_def, Y.tangentMatrix_change]
  exact tendsto_above_iff (E := E) (Y.tangentMatrix P B) ℓ

/-- A prescribed embedding need not be the ambient algebra map. -/
theorem FirstOrder.change (h : Y.FirstOrder P ℓ A) (i : D →ₐ[K] E) :
    Y.FirstOrder (Y.change i P) ℓ A := by
  obtain ⟨J, hJ, dJ, B, hc⟩ := h.2
  refine ⟨h.1.mono fun n hn => ?_, J, hJ, dJ, Y.tangentBasisChange P i B,
    (Y.tendsto_tangentMatrix_change_iff P i B).mpr hc⟩
  rw [← Y.change_act, hn]

/-- Descend by choosing a prolongation of each lower place and using the
induced topology on the lower completion. -/
theorem firstOrder_change_iff (Y : Model K) (i : D →ₐ[K] E) (P : Y.Pt D) :
    Y.FirstOrder (Y.change i P) ℓ A ↔ Y.FirstOrder P ℓ A := by
  refine ⟨fun h => ?_, fun h => h.change i⟩
  let B := Module.finBasis D (Y.TangentSpace P)
  refine ⟨h.1.mono fun n hn => Y.change_injective i ?_, _, inferInstance, inferInstance, B,
    (Y.tendsto_tangentMatrix_change_iff P i B).mp (h.tendsto _)⟩
  rw [Y.change_act, hn]

/-- The existential coefficient field in `DiffId` can be replaced by any
field of definition of the same complex point. -/
theorem diffId_change_iff [Algebra K ℂ] (Y : Model K) (i : D →ₐ[K] ℂ) (P : Y.Pt D) :
    Y.DiffId (Y.change i P) ℓ A ↔ Y.FirstOrder P ℓ A := by
  refine ⟨?_, fun h => ⟨D, inferInstance, inferInstance, inferInstance, i, P, rfl, h⟩⟩
  rintro ⟨F, _, _, _, j, Q, hQ, h⟩
  let L := i.fieldRange ⊔ j.fieldRange
  have : FiniteDimensional K i.fieldRange := i.toLinearMap.finiteDimensional_range
  have : FiniteDimensional K j.fieldRange := j.toLinearMap.finiteDimensional_range
  have : NumberField L := NumberField.of_module_finite K L
  let u : D →ₐ[K] L := i.codRestrict L.toSubalgebra fun x => (le_sup_left : i.fieldRange ≤ L) ⟨x, rfl⟩
  let v : F →ₐ[K] L := j.codRestrict L.toSubalgebra fun x => (le_sup_right : j.fieldRange ≤ L) ⟨x, rfl⟩
  have he : Y.change v Q = Y.change u P := by
    apply Y.change_injective L.val
    rw [← Y.change_comp, ← Y.change_comp]
    exact hQ
  apply (Y.firstOrder_change_iff u P).mp
  rw [← he]
  exact h.change v

#print axioms map_onReturns
#print axioms FirstOrder.tendsto
#print axioms FirstOrder.change
#print axioms firstOrder_change_iff
#print axioms diffId_change_iff
end TorsionFields.Geometry.Model
