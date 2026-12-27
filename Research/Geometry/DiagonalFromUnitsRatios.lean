import Research.Geometry.DiagonalFromUnits

/-! Moving prime ideals need not converge in the restricted product. Divide out
the principal generator first. A bounded-power relation on the ratios, together
with convergence of the unpowered returns, determines a single global scalar. -/

noncomputable section
namespace TorsionFields.Geometry
open Filter Topology DiagonalKernel TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
variable {ι : Type*} {l : Filter ι} [l.NeBot]

omit [NumberField K] [NumberField E] in
/-- Fixing one index bounds the ambiguity by a translate of the finite group
of `m`-th roots, independently of any choice of local place. -/
private lemma frequently_constant_ratio (P : Kˣ →* Eˣ) (α : ι → Kˣ) (θ : ι → Eˣ)
    {m : ℕ} (hm : 0 < m)
    (hr : ∀ᶠ k in l, ∀ᶠ i in l, (θ i / θ k) ^ m = P (α i / α k) ^ m) :
    ∃ β : Eˣ, ∃ᶠ i in l, θ i / P (α i) = β := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨k, hk⟩ := hr.exists
  let ρ (i : ι) := θ i / P (α i)
  have he : ∀ᶠ i in l, ∃ ζ : rootsOfUnity m E, ρ i = ζ.val * ρ k := by
    refine hk.mono fun i hi => ⟨⟨ρ i / ρ k, (mem_rootsOfUnity _ _).mpr ?_⟩,
      (div_mul_cancel _ _).symm⟩
    rw [map_div] at hi
    unfold ρ
    rw [div_div_div_comm, div_pow, hi, div_self']
  obtain ⟨ζ, hζ⟩ := frequently_exists.mp he.frequently
  exact ⟨ζ.val * ρ k, hζ⟩

private lemma localRow_of_principal_component (e : Emb E) (j : Emb K → K →ₐ[ℚ] E)
    (hj : ∀ τ, e.comp (j τ) = τ) (B : Row K) (v : Place ℚ) (t : IdeleGroup K) (a : Kˣ)
    (ht : component K v t = component K v (IdeleGroup.principalIdele K a)) :
    localRow j B v t = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (principalWeight j (indicator B) a).val := by
  obtain ⟨b, hb, he⟩ := exists_localRow_eq e j hj
    (weightNorm_principal_finite B (IdeleGroup.principalIdele K a) a rfl)
  have h : b = principalWeight j (indicator B) a :=
    Units.map_injective e.injective (hb.trans (principalWeight_map e j hj _ _).symm)
  rw [← h, ← he v]
  simp only [localRow, MonoidHom.coe_mk, OneHom.coe_mk, ht]

/-- Extend scalars in just one tensor block; the set of tested places can vary. -/
private lemma weightNorm_of_local_block (e : Emb E) (j : Emb K → K →ₐ[ℚ] E)
    (hj : ∀ τ, e.comp (j τ) = τ) {B : Row K} {v : Place ℚ} {u : IdeleGroup K} {β : Eˣ}
    (h : localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] β.val) :
    weightNorm (indicator B) v u = diag v (Units.map e.toMonoidHom β) := by
  apply Units.ext
  let f := AlgHom.id ℚ (v.adicCompletion ℚ)
  refine Eq.trans ?_ ((congrArg (Algebra.TensorProduct.map f e) h).trans
    (Algebra.TensorProduct.map_tmul f e 1 β.val))
  simp only [weightNorm, localRow, MonoidHom.coe_mk, OneHom.coe_mk, character,
    Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases hτ : τ ∈ B
  · simp only [indicator, hτ, ite_true, zpow_one]
    have he := Algebra.TensorProduct.map_comp f f e (j τ)
    rw [hj] at he
    exact DFunLike.congr_fun he (component K v u).val
  · simp [indicator, hτ]

/-- For a fixed finite set of targets we only require `π i` to be eventually
trivial in each target block. The error in `π i / u = (α i) · error i` tends
to one in the finite idèles. All places of the coefficient field above each
target see the same recurring ratio, not independently chosen local roots. -/
theorem exists_weightNorm_of_principal_ratios
    (B : Row K) (u : IdeleGroup K) (S : Finset (Place ℚ))
    (e : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, e.comp (j τ) = τ)
    (π : ι → IdeleGroup K) (α : ι → Kˣ) (θ : ι → Eˣ)
    (hu : Tendsto (fun i => (π i / u / IdeleGroup.principalIdele K (α i)).2) l (𝓝 1))
    (hπ : ∀ v ∈ S, ∀ᶠ i in l, component K v (π i) = 1)
    {m : ℕ} (hm : 0 < m) (hr : ∀ᶠ k in l, ∀ᶠ i in l,
      (θ i / θ k) ^ m = principalWeight j (indicator B) (α i / α k) ^ m)
    (hθ : ∀ v ∈ S, ∀ w : Above E v,
      Tendsto (fun i => algebraMap E (w.val.adicCompletion E) (θ i).val) l (𝓝 1)) :
    ∃ β : Eˣ, (∃ᶠ i in l, θ i / principalWeight j (indicator B) (α i) = β) ∧
      ∀ v ∈ S, weightNorm (indicator B) v u = diag v (Units.map e.toMonoidHom β) := by
  obtain ⟨β, hβ⟩ := frequently_constant_ratio _ α θ hm hr
  let t : ι → IdeleGroup K := fun i => (u.1, (π i / IdeleGroup.principalIdele K (α i)).2)
  have ht : Tendsto t l (𝓝 u) := by
    have h := hu.mul_const u.2
    simp only [← Prod.snd_mul, div_right_comm _ u, div_mul_cancel, one_mul] at h
    exact tendsto_const_nhds.prodMk_nhds h
  refine ⟨β, hβ, fun v hv => weightNorm_of_local_block e j hj ?_⟩
  apply (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := E) v).injective
  funext w
  change projection v w (localRow j B v u) = projection v w ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] β.val)
  rw [projection_tmul_one]
  have hp := ((continuous_localRow_projection j B v w).tendsto u).comp ht
  have hlim := hp.mul (hθ v hv w)
  rw [mul_one] at hlim
  refine tendsto_nhds_unique_of_frequently_eq hlim tendsto_const_nhds ?_
  refine (hβ.and_eventually (hπ v hv)).mono fun i hi => ?_
  have hc : component K v (t i) = component K v (IdeleGroup.principalIdele K (α i)⁻¹) := by
    rw [component_eq_of_finite_eq v (u := t i)
      (t := π i / IdeleGroup.principalIdele K (α i)) rfl, map_div, hi.2,
      one_div, map_inv, map_inv]
  change projection v w (localRow j B v (t i)) * algebraMap E (w.val.adicCompletion E) (θ i).val = _
  rw [localRow_of_principal_component e j hj B v _ _ hc, projection_tmul_one,
    ← map_mul, ← Units.val_mul, map_inv, ← div_eq_inv_mul, hi.1]

/-- One reference prime identifies the scalar even when the coefficient fields,
anchors and recurrent subsequences vary with the finite target set. -/
theorem mem_diagonal_of_finite_blocks (n : Emb K → ℤ) (u : IdeleGroup K)
    (h : ∀ S : Finset (Place ℚ), ∃ b : ℂˣ, ∀ v ∈ S, weightNorm n v u = diag v b) :
    u ∈ diagonal n := by
  let r := RayClass.rationalPrime ⟨2, Nat.prime_two⟩
  obtain ⟨b, hb⟩ := h {r}
  refine ⟨b, fun v => ?_⟩
  obtain ⟨c, hc⟩ := h {r, v}
  have he : c = b := diag_injective r ((hc r (by simp)).symm.trans (hb r (by simp)))
  rw [← he]
  exact hc v (by simp)

/-- Lower diagonal test with moving primes. The principal approximation can be
chosen once; the comparison exponent, common eigenfield and return values may
all depend on the target list. No a priori local diagonality is required. -/
theorem mem_diagonal_of_principal_ratio_limits (B : Row K) (u : IdeleGroup K)
    (π : ι → IdeleGroup K) (α : ι → Kˣ)
    (hu : Tendsto (fun i => (π i / u / IdeleGroup.principalIdele K (α i)).2) l (𝓝 1))
    (hπ : ∀ v, ∀ᶠ i in l, component K v (π i) = 1)
    (h : ∀ S : Finset (Place ℚ), ∃ (D : Type) (_ : Field D) (_ : NumberField D)
      (e : Emb D) (j : Emb K → K →ₐ[ℚ] D) (θ : ι → Dˣ) (m : ℕ),
      (∀ τ, e.comp (j τ) = τ) ∧ 0 < m ∧
      (∀ᶠ k in l, ∀ᶠ i in l, (θ i / θ k) ^ m = principalWeight j (indicator B) (α i / α k) ^ m) ∧
      ∀ v ∈ S, ∀ w : Above D v,
        Tendsto (fun i => algebraMap D (w.val.adicCompletion D) (θ i).val) l (𝓝 1)) :
    u ∈ diagonal (indicator B) := by
  apply mem_diagonal_of_finite_blocks
  intro S
  obtain ⟨D, _, _, e, j, θ, m, hj, hm, hr, hθ⟩ := h S
  obtain ⟨β, _, hβ⟩ := exists_weightNorm_of_principal_ratios B u S e j hj π α θ hu
    (fun v _ => hπ v) hm hr hθ
  exact ⟨_, hβ⟩

#print axioms exists_weightNorm_of_principal_ratios
#print axioms mem_diagonal_of_finite_blocks
#print axioms mem_diagonal_of_principal_ratio_limits

end TorsionFields.Geometry
