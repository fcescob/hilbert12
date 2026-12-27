import Research.Geometry.SignedRayFilter
import Research.Geometry.RankRelativeKernel
import Research.Geometry.RankRelativeContinuity

/-! Additive rigidity on the integral signed ray with finite rational rank of values. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NyllBridge NumberField Filter ConductorPower Multiplicative
open scoped Classical Topology

private lemma span_block_relation {F : Type} [Field F] [CharZero F] (V : Submodule ℚ F)
    [Module.Finite ℚ V] (u : Fin (Module.finrank ℚ V + 1) → Multiplicative F)
    (hu : ∀ i, (u i).toAdd ∈ V) :
    ∃ b : Fin (Module.finrank ℚ V + 1) → ℤ, b ≠ 0 ∧ (∏ i, u i ^ b i) = 1 := by
  let v (i) : V := ⟨(u i).toAdd, hu i⟩
  have h : ¬ LinearIndependent ℤ v := by
    intro hi
    have hcard := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hi).fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self _ hcard
  obtain ⟨b, hb, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨b, fun h0 => hi (congrFun h0 i), toAdd.injective ?_⟩
  simpa only [map_sum, map_zsmul, map_zero, toAdd_prod, toAdd_zpow, toAdd_one,
    Submodule.subtype_apply, v] using congrArg V.subtype hb

variable {K D F : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  [IsGalois ℚ D] [NormedField F] {m : Modulus K}

/-- The two ideals representing a fractional ray element can be chosen in the
same deeper signed ray on which the original character is small. -/
private lemma raySmall_of_signedRay_tendsto (hs : m.realPlaces = Finset.univ)
    (χ : rayMonoid m →* Multiplicative F)
    (ht : Tendsto (fun a => (χ a).toAdd) (signedRayFilter m) (𝓝 0))
    (f : principalRayUnits m →* Multiplicative F)
    (hf : ∀ x : principalRayUnits m, ∀ a b : rayMonoid m,
      PrincipalRatio a.val b.val x.val → f x = χ a / χ b) (ε : ℝ) (hε : 0 < ε) :
    RaySmall m (fun x => ‖(f x).toAdd‖ < ε) := by
  obtain ⟨n, hn, hsmall⟩ := eventually_signedRayFilter.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))
  refine ⟨n, hn.2, by rw [hs]; exact Finset.subset_univ _, fun x hx => ?_⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_principalRatio_of_ray (m := n) (α := x.val) hx
  let a' : rayMonoid m := ⟨_, (containsRay_rayMonoid m).mono hn.1 a ha⟩
  let b' : rayMonoid m := ⟨_, (containsRay_rayMonoid m).mono hn.1 b hb⟩
  have ha' := hsmall a' (containsRay_rayMonoid n a ha)
  have hb' := hsmall b' (containsRay_rayMonoid n b hb)
  rw [dist_zero_right] at ha' hb'
  rw [hf x a' b' hab, toAdd_div]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add ha' hb').trans_eq (add_halves ε))

variable [CharZero F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- A signed-ray additive character of finite rational rank is trivial. Only the
field containing the base embeddings needs to split at the chosen prime. -/
theorem additive_signedRay_zero (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
    (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p) (hj : Function.Injective j)
    (hs : m.realPlaces = Finset.univ) (χ : rayMonoid m →* Multiplicative F)
    (hr : Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (χ a).toAdd)))
    (ht : Tendsto (fun a => (χ a).toAdd) (signedRayFilter m) (𝓝 0)) : χ = 1 := by
  obtain ⟨f, hf⟩ := (containsRay_rayMonoid m).exists_hom χ
  let V := Submodule.span ℚ (Set.range fun a => (χ a).toAdd)
  have : Module.Finite ℚ V := hr
  have hV (a : rayMonoid m) : (χ a).toAdd ∈ V := Submodule.subset_span ⟨a, rfl⟩
  have hfV (x : principalRayUnits m) : (f x).toAdd ∈ V := by
    obtain ⟨a, b, hab⟩ := (containsRay_rayMonoid m).pair x
    rw [hf x a b hab, toAdd_div]
    exact V.sub_mem (hV a) (hV b)
  have htf := tendsto_relative_add_of_raySmall ι j hm hj f
    (raySmall_of_signedRay_tendsto hs χ ht f hf)
  let e := Fintype.equivFin (Emb K)
  let d := (MulEquiv.arrowCongr e (MulEquiv.refl (U p))).toMonoidHom.comp (rayTuple ι j hm)
  have hle : comap d (𝓝 1) ≤ comap (rayTuple ι j hm) (𝓝 1) := by
    apply Tendsto.le_comap
    refine tendsto_pi_nhds.mpr fun i => ?_
    obtain ⟨l, rfl⟩ := e.symm.surjective i
    exact tendsto_pi_nhds.mp (show Tendsto d (comap d (𝓝 1)) (𝓝 1) from tendsto_comap) l
  have : Nonempty (Emb K) := ⟨IsAlgClosed.lift⟩
  obtain ⟨M, hM, hpow⟩ := finite_rank_relative_pow_eq_one hp Fintype.card_pos ι _
    (independent_rayConjugates m (j ∘ e.symm) (hj.comp e.symm.injective)) d
    (fun x l => rayTuple_apply ι j hm x (e.symm l)) f (htf.mono_left hle)
    (m := Module.finrank ℚ V + 1) (fun x => span_block_relation V (fun i => f (x i))
      (fun i => hfV (x i)))
  have he (x : principalRayUnits m) : f x = 1 := by
    apply toAdd.injective
    rw [toAdd_one, ← nsmul_eq_zero_iff_right hM.ne', ← toAdd_pow, hpow, toAdd_one]
  refine MonoidHom.ext fun a => ?_
  obtain ⟨b, hb, hba⟩ := a.property
  obtain ⟨z, hz, hzb⟩ := (DivisionPoints.RayGroup.idealClass_eq_iff b 1).mp
    (hb.trans (map_one _).symm)
  let x : principalRayUnits m :=
    ⟨Units.mk0 z (DivisionPoints.RayGroup.rayCongruentOne_ne_zero hz), hz⟩
  have hax : PrincipalRatio a.val (1 : rayMonoid m).val x.val := by
    rw [← hba]
    exact (principalRatio_iff _ _ _).mpr hzb
  have h := hf x a 1 hax
  rw [he, map_one, div_one] at h
  exact h.symm

#print axioms additive_signedRay_zero
end TorsionFields.Geometry.RankTest
