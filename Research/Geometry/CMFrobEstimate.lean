import Research.Geometry.CMReduction

/-! The integral CM scalar of a relative Frobenius and its estimates at finite and infinite places. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.GoodModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing
open scoped MonoidalCategory

variable {E : Type} [Field E] [CMType E] {L : Type} [Field L] [NumberField L]
  {η : L →+* ℂ} (G : GoodModel E L η) (V : ValuationSubring ℂ)
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p]

include p

/-- The order acts faithfully even on the points of the geometric reduction. A nonzero
scalar cannot kill a generator at a level exceeding its absolute norm. -/
theorem special_scalar_points_injective :
    Function.Injective (fun a : 𝓞 E ↦ fun x : 𝟙_ _ ⟶ G.special V ↦ a • x) := by
  intro a b hab
  by_contra hne
  let D := (Ideal.span {a - b}).absNorm
  have hD : 0 < D := Nat.pos_of_ne_zero (by simp [D, sub_ne_zero.mpr hne])
  let n := p * D + 1
  obtain ⟨x, _, ann⟩ := G.special_generator V n (Nat.succ_ne_zero _)
    (box_modulus_coprime (dvd_refl p) D)
  have div := (ann (a - b)).mp (by rw [sub_smul, sub_eq_zero]; exact congrFun hab x)
  have norm_div := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr div)
  rw [Ideal.absNorm_span_natCast] at norm_div
  have large : D < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos)
  exact large.not_ge ((Nat.le_self_pow Module.finrank_pos.ne' n).trans (Nat.le_of_dvd hD norm_div))

theorem special_scalar_injective :
    Function.Injective (fun a : 𝓞 E ↦ a • 𝟙 (G.special V)) := by
  intro a b hab
  apply G.special_scalar_points_injective V (p := p)
  funext x
  simpa only [ModuleObj.comp_smul, Category.comp_id] using congrArg (x ≫ ·) hab

/-- The twist projection is used only to detect points. The projective line can be
any one with the specified multiplier; its descent data are not needed here. -/
theorem special_frobenius_estimate [IsAlgClosed (ResidueField V)]
    [_root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})]
    {ι : Type} [Finite ι] {N : LineBundle (G.special V).left ι}
    (emb : N.IsProjEmbedding (G.special V).hom) (par : N.picClass.ParallelogramLaw)
    {h : ℕ} {F : G.special V ⟶ G.special V} [IsLinear (R := 𝓞 E) F]
    {π : (G.special V).left ⟶ (G.special V).left}
    (frob : F.left ≫ π = absFrobenius (l := p) h (G.special V))
    (pull : N.picClass.pull F.left = p ^ h • N.picClass) :
    ∃ d : 𝓞 E, F = d • 𝟙 (G.special V) ∧ d ≠ 0 ∧
      (∀ n : ℕ, n ≠ 0 → n.Coprime p → IsUnit (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 E)}) d)) ∧
      (∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h) ∧
      ∀ α b : 𝓞 E, α ^ h • 𝟙 (G.special V) = (b • 𝟙 (G.special V)) ≫ F → α ^ h = b * d := by
  obtain ⟨d, hd⟩ := G.special_centralizer V (p := p) emb par F
  have inj : Function.Injective (fun x : 𝟙_ _ ⟶ G.special V ↦ d • x) := by
    intro x y hxy
    apply frobenius_injective_on_points frob
    change x ≫ F = y ≫ F
    rw [hd, ModuleObj.comp_smul, ModuleObj.comp_smul, Category.comp_id, Category.comp_id]
    exact hxy
  have faithful := G.special_scalar_injective V (p := p)
  refine ⟨d, hd, ?_, ?_, ?_, ?_⟩
  · intro hzero
    apply one_ne_zero (α := 𝓞 E)
    apply G.special_scalar_points_injective V (p := p)
    funext x
    apply inj
    simp only [hzero, zero_smul]
  · intro n hn hnp
    apply isUnit_mod_of_injective_on_torsion hn (G.special_generator V n hn hnp)
    exact fun x _ hx ↦ inj (hx.trans (smul_zero d).symm)
  · intro τ
    have hp := (Fact.out : p.Prime)
    have bound := norm_conjugate_le_sqrt hp emb par faithful (m := 1) (a := d) one_ne_zero
      (Nat.pow_pos hp.pos (n := h)) (hd.symm.trans (one_smul ℤ F).symm) pull τ.toRingHom
    have root : Real.sqrt ((p : ℝ) ^ h) = (Real.sqrt p) ^ h := by
      rw [← Real.sqrt_sq (show 0 ≤ (Real.sqrt p) ^ h by positivity), pow_right_comm,
        Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [Int.cast_one, div_one, Nat.cast_pow, root] at bound
    exact bound
  · intro α b eqn
    rw [hd, ModuleObj.comp_smul, Category.comp_id, smul_smul, mul_comm d b] at eqn
    exact faithful eqn

end TorsionFields.Geometry.CMModel.GoodModel
