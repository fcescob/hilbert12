import Research.Geometry.RankRelativeGraph
import Research.Geometry.RankRelativeBounds
import Research.Geometry.RankRelativeKernel
import Research.Geometry.RankDirections

/-! A split tuple controls characters with values in an arbitrary algebraic extension.
The output exponent absorbs the finite index of the closed kernel. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Filter Topology PadicInt

variable {A : Type*} [CommGroup A] {D E F : Type} [Field D] [NumberField D]
  [Field E] [NumberField E] [NormedField F] {p k : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

omit [NumberField E] [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] in
private lemma tendsto_monomial {n : ℕ} (f : Fin n → A →* Eˣ) (a : Fin n → ℤ)
    (ρ : Eˣ →* Fˣ) (l : Filter A) (hf : ∀ i, Tendsto (fun x => (ρ (f i x)).val) l (𝓝 1)) :
    Tendsto (ρ.comp (∏ i, f i ^ a i)) l (𝓝 1) := by
  have ht (i) : Tendsto (fun x => ρ (f i x)) l (𝓝 1) :=
    Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr (hf i)
  simpa only [MonoidHom.comp_apply,MonoidHom.finsetProd_apply,MonoidHom.zpow_apply,
    map_prod,map_zpow,one_zpow,Finset.prod_const_one,Function.comp_def,MonoidHom.coe_comp,
    show (⇑(∏ i, f i ^ a i)) = (fun x => ∏ i, f i x ^ a i) by
      ext x; simp [MonoidHom.finsetProd_apply]] using
    tendsto_finsetProd Finset.univ (fun i _ => (ht i).zpow (a i))

/-- The extension `E` need not admit an embedding into `ℚp`. The split test
characters, but not the unknown character, come from `D`. -/
theorem relative_monomial (hp : 2 < p) (hk : 0 < k) (ι : D →+* ℚ_[p]) (ρ : E →+* F)
    (τ : Fin k → A →* Dˣ) (s : Fin k → A →* Eˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (hs : ∃ x : Fin 1 → A, Independent (fun i j => (s j (x i) : E)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    (he : ∀ x j, ρ (s j x : E) = algebraMap ℚ_[p] F ((d x j).val.val : ℚ_[p]))
    (φ : A →* Eˣ) (hc : Tendsto (fun x => ρ (φ x).val) (comap d (𝓝 1)) (𝓝 1))
    (hb : ∀ x, ‖ρ (φ x).val - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ (b : ℕ) (c : Fin k → ℤ), 0 < b ∧ ∀ x : A, φ x ^ b = ∏ j, s j x ^ c j := by
  let f : Fin (k+1) → A →* Eˣ := Fin.cons φ s
  let μ : Eˣ →* Fˣ := Units.map ρ.toMonoidHom
  rcases multiplicative_dichotomy f (tests (k+1)) with ⟨a,ha,m,hm⟩ | ⟨x,hx⟩
  · have ht (i) : Tendsto (fun z => (μ (f i z)).val) (comap d (𝓝 1)) (𝓝 1) := by
      cases i using Fin.cases with
      | zero => exact hc
      | succ j =>
        change Tendsto (fun z => ρ (s j z : E)) _ _
        simp_rw [he]
        have h : Continuous (fun u : U p => algebraMap ℚ_[p] F (u.val.val : ℚ_[p])) :=
          (continuous_algebraMap _ _).comp (isOpenEmbedding_coe.continuous.comp U.continuous_val)
        have ht' : Tendsto d (comap d (𝓝 1)) (𝓝 1) := tendsto_comap
        simpa only [Function.comp_def,Pi.one_apply,Subgroup.coe_one,Units.val_one,coe_one,map_one]
          using (h.tendsto _).comp (tendsto_pi_nhds.mp ht' j)
    let χ := μ.comp (∏ i, f i ^ a i)
    have heq (z : A) : χ z = μ (∏ i, f i z ^ a i) := by
      simp only [χ,MonoidHom.comp_apply,MonoidHom.finsetProd_apply,MonoidHom.zpow_apply]
    have hfin (x : Fin (m+1) → A) : ∃ b : Fin (m+1) → ℤ, b ≠ 0 ∧
        (∏ i, χ (x i) ^ b i) = 1 := by
      obtain ⟨b,hb',hr⟩ := hm x
      exact ⟨b,hb',by simpa only [heq,map_prod,map_zpow,map_one] using congrArg μ hr⟩
    obtain ⟨M,hM,hpow⟩ := finite_rank_relative_pow_eq_one hp hk ι τ hτ d hd χ
      (tendsto_monomial f a μ _ ht) hfin
    apply monomial_of_relation φ s hs (fun j => a j * (M : ℤ))
    · intro h
      apply ha
      funext i
      exact (mul_eq_zero.mp (congrFun h i)).resolve_right (Int.natCast_ne_zero.mpr hM.ne')
    · intro z
      have hinj : Function.Injective μ := Units.map_injective ρ.injective
      apply hinj
      simp only [zpow_mul,zpow_natCast,Finset.prod_pow,map_pow,map_one]
      rw [← heq]
      exact hpow z
  · obtain ⟨g,hg,hgen⟩ := relative_graph hp d (μ.comp φ) hc hb
    exfalso
    apply not_in_rank_extension ρ hx (Nat.lt_succ_self k) g hg
    intro i
    convert hgen (x i) using 1
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact he _ _

#print axioms relative_monomial
end TorsionFields.Geometry.RankTest
