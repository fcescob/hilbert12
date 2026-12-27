import Universal.Forms

noncomputable section
open Filter IntermediateField NumberField
open scoped Classical Topology
namespace TorsionFields

section Approximation

variable {K : Type} [Field K] [NumberField K]

/-- Along a line in a primitive direction, two different rational parameters
in the same intermediate field force that field to contain the direction. -/
private lemma exists_primitive_near (y : K) (P : K → Prop)
    (hP : ∀ a : K, ∀ᶠ q : ℚ in 𝓝 0, P (y + q • a)) :
    ∃ x : K, ℚ⟮x⟯ = ⊤ ∧ P x := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  let S := {q : ℚ | P (y + q • a)}
  have : Infinite S := Set.infinite_coe_iff.mpr (infinite_of_mem_nhds 0 (hP a))
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K ⟨a, ha⟩
  obtain ⟨s, t, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun s : S => ℚ⟮y + s.val • a⟯)
  refine ⟨y + s.val • a, ?_, s.property⟩
  let E := ℚ⟮y + s.val • a⟯
  have hs : y + s.val • a ∈ E := mem_adjoin_simple_self ℚ _
  have ht : y + t.val • a ∈ E := by
    change E = ℚ⟮y + t.val • a⟯ at he
    rw [he]
    exact mem_adjoin_simple_self ℚ _
  have hd := E.sub_mem hs ht
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hd
  have hst : s.val - t.val ≠ 0 := sub_ne_zero.mpr (mt Subtype.ext hne)
  have hmem := E.smul_mem hd (x := (s.val - t.val)⁻¹)
  rw [inv_smul_smul₀ hst] at hmem
  exact top_unique (ha ▸ (adjoin_simple_le_iff.mpr hmem) : ⊤ ≤ E)

private lemma place_limit (v : InfinitePlace K) (y a : K) :
    Tendsto (fun q : ℚ => v (y + q • a)) (𝓝 0) (𝓝 (v y)) := by
  have hc : Continuous (fun q : ℚ => (q : ℂ)) :=
    Complex.continuous_ofReal.comp Rat.continuous_coe_real
  have ht : Continuous (fun q : ℚ => ‖v.embedding y + (q : ℂ) * v.embedding a‖) :=
    (continuous_const.add (hc.mul continuous_const)).norm
  simp_rw [← v.norm_embedding_eq, Algebra.smul_def, map_add, map_mul,
    RingHom.map_rat_algebraMap]
  simpa using ht.tendsto 0

/-- Separate one infinite place by weak approximation, then perturb without
losing any of the strict inequalities. -/
lemma exists_primitive_separating (v : InfinitePlace K) :
    ∃ x : K, ℚ⟮x⟯ = ⊤ ∧ v x < 1 ∧ ∀ w : InfinitePlace K, w ≠ v → 1 < w x := by
  obtain ⟨b, hb, hb'⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun w : InfinitePlace K => w.val) (fun w => w.isNontrivial)
    (fun _ _ h => InfinitePlace.eq_iff_isEquiv.not.mp h) v
  have hn : b ≠ 0 := (InfinitePlace.pos_iff (w := v)).mp (zero_lt_one.trans hb)
  have hv : v b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hb
  have hw (w : InfinitePlace K) (h : w ≠ v) : 1 < w b⁻¹ := by
    rw [map_inv₀, one_lt_inv₀ (InfinitePlace.pos_iff.mpr hn)]
    exact hb' w h
  apply exists_primitive_near b⁻¹
  intro a
  refine ((place_limit v b⁻¹ a).eventually (gt_mem_nhds hv)).and (eventually_all.mpr ?_)
  intro w
  by_cases h : w = v
  · simp [h]
  · exact ((place_limit w b⁻¹ a).eventually (lt_mem_nhds (hw w h))).mono fun _ hz _ => hz

theorem exists_good (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ x : K, Good x := by
  let v := InfinitePlace.mk (algebraMap K ℂ)
  obtain ⟨x, hx, hv, hw⟩ := exists_primitive_separating v
  refine ⟨x, hx, hv, ?_⟩
  have eqv (r : K →+* ℝ) (hr : |r x| ≤ 1) :
      InfinitePlace.mk ((algebraMap ℝ ℂ).comp r) = v := by
    by_contra h
    exact (not_lt.mpr hr) (by simpa using hw _ h)
  intro r s hr hs
  have he := InfinitePlace.mk_eq_iff.mp ((eqv r hr).trans (eqv s hs).symm)
  ext a
  rcases he with he | he <;>
    simpa [ComplexEmbedding.conjugate_coe_eq] using DFunLike.congr_fun he a

end Approximation

section RealActions

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Changing the lift of the same real embedding only conjugates the action. -/
lemma realAction.conjugate {v : K →+* ℝ} {σ τ : Gal(ℂ/K)}
    (hσ : realAction K v σ) (hτ : realAction K v τ) :
    ∃ ρ : Gal(ℂ/K), ρ * σ = τ * ρ := by
  obtain ⟨t, ht, hσ⟩ := hσ
  obtain ⟨u, hu, hτ⟩ := hτ
  let ρ : Gal(ℂ/K) := AlgEquiv.ofRingEquiv (f := t.trans u.symm) (by
    intro a
    exact u.symm_apply_eq.mpr ((ht a).trans (hu a).symm))
  have hρ (z : ℂ) : u (ρ z) = t z := u.apply_symm_apply _
  refine ⟨ρ, AlgEquiv.ext fun z => u.injective ?_⟩
  change u (ρ (σ z)) = u (τ (ρ z))
  rw [hρ, hσ, hτ, hρ]

variable (L : Type*) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
  [IsAbelianGalois K L]

lemma realAction.restrictNormal_eq {v : K →+* ℝ} {σ τ : Gal(ℂ/K)}
    (hσ : realAction K v σ) (hτ : realAction K v τ) :
    σ.restrictNormal L = τ.restrictNormal L := by
  obtain ⟨ρ, hρ⟩ := hσ.conjugate hτ
  have h := congrArg (AlgEquiv.restrictNormalHom (F := K) (K₁ := ℂ) L) hρ
  rw [map_mul, map_mul, mul_comm' _ ((AlgEquiv.restrictNormalHom L) ρ)] at h
  exact mul_left_cancel h

variable [NumberField K] {x : K}

theorem Good.evenAtSmall_of_restrict (hx : Good x) {χ : Gal(ℂ/K) → ℂ}
    (hχ : ∀ σ τ : Gal(ℂ/K), σ.restrictNormal L = τ.restrictNormal L → χ σ = χ τ) :
    EvenAtSmall x χ := by
  intro v w hv hw σ τ hσ hτ
  obtain rfl := hx.2.2 v w hv hw
  exact hχ σ τ (hσ.restrictNormal_eq L hτ)

theorem Good.evenAtSmall (hx : Good x) (χ : Gal(L/K) → ℂ) :
    EvenAtSmall x (fun σ => χ (σ.restrictNormal L)) :=
  hx.evenAtSmall_of_restrict L fun _ _ h => congrArg χ h

end RealActions
end TorsionFields
