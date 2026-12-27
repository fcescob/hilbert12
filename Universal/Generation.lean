import Universal.Projection
import Universal.Places

/-! Lift the single-argument theorem to infinite sets and identify the exact
fixed-field condition at the small real places. -/

noncomputable section
namespace TorsionFields
open IntermediateField Filter Polynomial
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}

/-- The arithmetic input to the harmonic proof, proved from transfer in Coverage. -/
def Coverage (x : K) : Prop :=
  ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
    Compatible x L → ∀ᶠ k in atTop, Covered x L k

lemma realAction.on_torsion {v : K →+* ℝ} {σ : Gal(ℂ/K)}
    (hv : realAction K v σ) {q : ℂ} (hq : q ∈ torsion) : σ q = q⁻¹ := by
  obtain ⟨t,_,h⟩ := hv
  obtain ⟨n,hn,he⟩ := hq
  apply t.injective
  rw [h,map_inv₀]
  exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
    (show t q ^ n = 1 by rw [← map_pow,he,map_one]) hn.ne')).symm

theorem real_F (hx : ‖algebraMap K ℂ x‖ < 1) {q : ℂ} (hq : q ∈ torsion) :
    EvenAtSmall x (fun σ => σ (F (algebraMap K ℂ x) q)) := by
  intro v w hv hw σ τ hσ hτ
  obtain ⟨n,hn,he⟩ := hq
  dsimp only
  rw [F_orbit x hx hn he,F_orbit x hx hn he,hσ.on_torsion ⟨n,hn,he⟩,
    hτ.on_torsion ⟨n,hn,he⟩]
  have hm {k : ℕ} (a : Word k) :
      mode (algebraMap K ℂ x) a σ.toRingEquiv = mode (algebraMap K ℂ x) a τ.toRingEquiv :=
    (mode_realAction a hv hσ).trans (mode_realAction a hw hτ).symm
  simp only [hm]

lemma equal_on_adjoin {S : Set ℂ} {σ τ : Gal(ℂ/K)} (h : ∀ z ∈ S, σ z = τ z) :
    ∀ z ∈ IntermediateField.adjoin K S, σ z = τ z := by
  let E := IntermediateField.adjoin K S
  have he : σ.toAlgHom.comp E.val = τ.toAlgHom.comp E.val := adjoin_algHom_ext K h
  intro z hz
  exact DFunLike.congr_fun he (⟨z,hz⟩ : E)

theorem signed_upper (hx : ‖algebraMap K ℂ x‖ < 1) {S : Set ℂ} (hS : S ⊆ torsion) :
    (IntermediateField.adjoin K (F (algebraMap K ℂ x) '' S) : Set ℂ) ⊆ signedValues x := by
  let V := F (algebraMap K ℂ x) '' S
  let E := IntermediateField.adjoin K V
  have ha : ∀ z ∈ V, IsAlgebraic K z := by
    rintro z ⟨q,hq,rfl⟩
    exact isAlgebraic_F x hx (hS hq)
  have : Algebra.IsAlgebraic K E := isAlgebraic_adjoin fun z hz => (ha z hz).isIntegral
  have : IsAbelianGalois K E := isAbelianGalois_adjoin_of_complex_commute ha (by
    rintro z ⟨q,hq,rfl⟩
    exact commute_F x hx (hS hq))
  intro z hz
  have hz' : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : E)).algHom E.val
  obtain ⟨hfd,hgal⟩ := finite_abelian_of_complex_commute hz' (commute_of_mem_abelian E hz)
  refine ⟨⟨K⟮z⟯,hfd,hgal,mem_adjoin_simple_self _ _⟩,?_⟩
  intro v w hv hw σ τ hσ hτ
  apply equal_on_adjoin (S := V) _ _ hz
  rintro z ⟨q,hq,rfl⟩
  exact real_F hx (hS hq) v w hv hw σ τ hσ hτ

lemma unbounded_orders {S : Set ℂ} (hS : S ⊆ torsion) (hi : S.Infinite) (r : ℝ) :
    ∃ q ∈ S, ∃ n : ℕ, r < n ∧ IsPrimitiveRoot q n := by
  obtain ⟨N,hN⟩ := exists_nat_gt r
  let A := (Finset.range N).biUnion fun i => nthRootsFinset i (1 : ℂ)
  obtain ⟨q,hq,hout⟩ := Set.not_subset.mp (show ¬ S ⊆ (A : Set ℂ) from
    fun hs => hi (A.finite_toSet.subset hs))
  have ho : 0 < orderOf q := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr (hS hq))
  have hno : N ≤ orderOf q := by
    by_contra! h
    exact hout (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr h,
      (mem_nthRootsFinset ho _).mpr (pow_orderOf_eq_one q)⟩)
  exact ⟨q,hq,orderOf q,hN.trans_le (by exact_mod_cast hno),IsPrimitiveRoot.orderOf q⟩

variable [NumberField K]

theorem Coverage.infinite {S : Set ℂ} (hc : Coverage x) (hx : ‖algebraMap K ℂ x‖ < 1)
    (hS : S ⊆ torsion) (hi : S.Infinite) :
    (IntermediateField.adjoin K (F (algebraMap K ℂ x) '' S) : Set ℂ) = signedValues x := by
  apply Set.Subset.antisymm (signed_upper hx hS)
  rintro z ⟨⟨E,hfin,hgal,hz⟩,he⟩
  have ha : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : E)).algHom E.val
  obtain ⟨hfd,hab⟩ := finite_abelian_of_complex_commute ha (commute_of_mem_abelian E hz)
  have hcmp : Compatible x K⟮z⟯ := by
    intro v w hv hw σ τ hσ hτ
    exact equal_on_adjoin (by rintro _ rfl; exact he v w hv hw σ τ hσ hτ)
  obtain ⟨J,hJ,hcov⟩ := ((eventually_ge_atTop 2).and (hc _ hcmp)).exists
  obtain ⟨q,hq,n,hn,hp⟩ := unbounded_orders hS hi (threshold K J)
  have hl := (single_trace hx hJ hcov hn hp).1
  exact (hl.trans (IntermediateField.adjoin.mono K _ _ (Set.singleton_subset_iff.mpr
    (show F (algebraMap K ℂ x) q ∈ F (algebraMap K ℂ x) '' S from ⟨q,hq,rfl⟩))))
      (mem_adjoin_simple_self K z)

lemma torsion_infinite : torsion.Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := (hf.image orderOf).bddAbove
  have : NeZero (N+1) := ⟨Nat.succ_ne_zero _⟩
  have h := hN (show N+1 ∈ orderOf '' torsion from
    ⟨principal (N+1),⟨N+1,Nat.succ_pos _,(principal_primitive _).pow_eq_one⟩,
      (principal_primitive _).eq_orderOf.symm⟩)
  exact (Nat.not_succ_le_self N) h

theorem Good.compatible (hx : Good x) (L : IntermediateField K ℂ) [IsAbelianGalois K L] :
    Compatible x L := by
  intro v w hv hw σ τ hσ hτ z hz
  obtain rfl := hx.2.2 v w hv hw
  have he := hσ.restrictNormal_eq L hτ
  exact (AlgEquiv.restrictNormal_commutes σ L ⟨z,hz⟩).symm.trans
    ((congrArg (fun g : Gal(L/K) => (g ⟨z,hz⟩ : ℂ)) he).trans
      (AlgEquiv.restrictNormal_commutes τ L ⟨z,hz⟩))

theorem Good.unrestricted (hx : Good x) : signedValues x = abelianValues K := by
  refine Set.Subset.antisymm (fun _ hz => hz.1) ?_
  rintro z ⟨E,hfd,hab,hz⟩
  exact ⟨⟨E,hfd,hab,hz⟩,fun v w hv hw σ τ hσ hτ => hx.compatible E v w hv hw σ τ hσ hτ z hz⟩

theorem Coverage.generated_eq (hc : Coverage x) (hx : Good x) :
    (generated K x : Set ℂ) = abelianValues K :=
  (hc.infinite hx.2.1 (Set.Subset.refl torsion) torsion_infinite).trans hx.unrestricted

end TorsionFields
