import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined

open Filter
open scoped Classical Topology

variable {L M : PeriodPair}

/-- Evenness rules out a simple pole once the double pole has been cancelled. -/
private lemma remove_even_pole {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z)
    (hsq : AnalyticAt ℂ (fun z => z ^ 2 * f z) 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f z = g z := by
  let F (z : ℂ) := z ^ 2 * f z
  change AnalyticAt ℂ F 0 at hsq
  have hneg : (fun z => F (-z)) = F := by
    funext z
    simp only [F, neg_sq, heven]
  have hd : deriv F 0 = 0 := by
    rw [← CharZero.eq_neg_self_iff]
    simpa only [hneg, neg_zero] using deriv_comp_neg F 0
  have horder : (↑(2 : ℕ)) ≤ analyticOrderAt F 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsq).mpr
    intro i hi
    interval_cases i
    · simp [F]
    · simpa only [iteratedDeriv_one] using hd
  obtain ⟨g, hg, hFg⟩ := (natCast_le_analyticOrderAt hsq).mp horder
  refine ⟨g, hg, ?_⟩
  filter_upwards [hFg] with z hz hne
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  simpa only [sub_zero, smul_eq_mul] using hz

/-- Fill the removable singularities by periodicity and apply Liouville's theorem. -/
private lemma elliptic_const {f : ℂ → ℂ}
    (hper : ∀ z w, w ∈ M.lattice → f (z + w) = f z)
    (heven : ∀ z, f (-z) = f z) (han : ∀ z, z ∉ M.lattice → AnalyticAt ℂ f z)
    (hsq : AnalyticAt ℂ (fun z => z ^ 2 * f z) 0)
    {z a : ℂ} (hz : z ∉ M.lattice) (ha : a ∉ M.lattice) : f z = f a := by
  obtain ⟨g, hg, hfg⟩ := remove_even_pole heven hsq
  let G (x : ℂ) := if x ∈ M.lattice then g 0 else f x
  have hp (x w : ℂ) (hw : w ∈ M.lattice) : G (x + w) = G x := by
    have hm : x + w ∈ M.lattice ↔ x ∈ M.lattice :=
      M.lattice.toAddSubgroup.add_mem_cancel_right (y := x) hw
    simp only [G, hm, hper x w hw]
  have hG₀ : AnalyticAt ℂ G 0 := by
    apply hg.congr
    filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds 0, hfg] with x hx hfx
    by_cases hx₀ : x = 0
    · simp [G, hx₀]
    · have hnot : x ∉ M.lattice := fun h => hx ⟨h, hx₀⟩
      simp only [G, ite_eq_right hnot, hfx hx₀]
  have hG : Differentiable ℂ G := by
    intro x
    apply AnalyticAt.differentiableAt
    by_cases hx : x ∈ M.lattice
    · have hshift : G ∘ (· - x) = G := by
        funext y
        exact (hp (y - x) x hx).symm.trans (by rw [sub_add_cancel])
      rw [← sub_self x] at hG₀
      exact hshift ▸ hG₀.comp (f := (· - x)) (by fun_prop)
    · apply (han x hx).congr
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
      exact (ite_eq_right hy).symm
  have hb := (IsZLattice.isCompact_range_of_periodic M.lattice G hG.continuous hp).isBounded
  simpa only [G, ite_eq_right hz, ite_eq_right ha] using hG.apply_eq_apply_of_bounded hb z a

variable {ι : Type} [Fintype ι] [Zero ι] {t : ι → ℂ}

private def translateProd (L : PeriodPair) (t : ι → ℂ) (a z : ℂ) : ℂ :=
  ∏ i, (L.weierstrassP (z + t i) - L.weierstrassP a)

private def leadingCoeff (L : PeriodPair) (t : ι → ℂ) (a : ℂ) : ℂ :=
  ∏ i ∈ Finset.univ.erase (0 : ι), (L.weierstrassP (t i) - L.weierstrassP a)

private lemma Reps.reindex_prod (h : Reps L M t) (u : ι → ℂ) (hu : ∀ i, u i ∈ M.lattice)
    (hinj : ∀ i j, u i - u j ∈ L.lattice → i = j) (a z : ℂ) :
    translateProd L u a z = translateProd L t a z := by
  choose e he using fun i => h.cover _ (hu i)
  have heinj : Function.Injective e := by
    intro i j hij
    apply hinj
    have hi := he i
    rw [hij] at hi
    simpa only [sub_sub_sub_cancel_right] using L.lattice.sub_mem hi (he j)
  refine Fintype.prod_bijective e heinj.bijective_of_finite _ _ ?_
  intro i
  have hp := L.weierstrassP_add_coe (z + t (e i)) ⟨_, he i⟩
  change L.weierstrassP (z + t (e i) + (u i - t (e i))) = _ at hp
  rw [show z + t (e i) + (u i - t (e i)) = z + u i by abel] at hp
  rw [hp]

omit [Fintype ι] [Zero ι] in
private lemma analyticAt_translateProd (s : Finset ι) (a z : ℂ)
    (hoff : ∀ i ∈ s, z + t i ∉ L.lattice) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, (L.weierstrassP (w + t i) - L.weierstrassP a)) z := by
  refine Finset.analyticAt_fun_prod s ?_
  intro i hi
  have han := L.analyticOnNhd_weierstrassP _ (hoff i hi)
  exact (han.comp (f := (· + t i)) (by fun_prop)).sub (analyticAt_const ..)

/-- Only the factor indexed by zero contributes to the double pole. -/
private lemma Reps.analyticAt_sq_mul_difference (h : Reps L M t) (a : ℂ) :
    AnalyticAt ℂ (fun z => z ^ 2 * (translateProd L t a z -
      M.weierstrassP z * leadingCoeff L t a)) 0 := by
  let B (z : ℂ) := ∏ i ∈ Finset.univ.erase (0 : ι),
    (L.weierstrassP (z + t i) - L.weierstrassP a)
  have hB : AnalyticAt ℂ B 0 := by
    apply analyticAt_translateProd
    intro i hi
    rw [zero_add]
    exact h.off (Finset.mem_erase.mp hi).1
  have hreg : AnalyticAt ℂ (fun z =>
      (z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * L.weierstrassP a) * B z -
      (z ^ 2 * M.weierstrassPExcept 0 z + 1) * leadingCoeff L t a) 0 := by
    have hL := L.analyticAt_weierstrassPExcept 0
    have hM := M.analyticAt_weierstrassPExcept 0
    fun_prop
  refine hreg.congr (Eventually.of_forall ?_)
  intro z
  by_cases hz : z = 0
  · simp [hz, B, leadingCoeff]
  have hw (P : PeriodPair) : z ^ 2 * P.weierstrassP z = z ^ 2 * P.weierstrassPExcept 0 z + 1 := by
    simpa [hz] using P.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem _) z
  have he : translateProd L t a z = (L.weierstrassP z - L.weierstrassP a) * B z := by
    rw [translateProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ι)), h.zero, add_zero]
  dsimp only
  rw [← hw L, ← hw M, he]
  ring

/-- Norm of a Weierstrass difference along the quotient by the finite subgroup `M/L`. -/
theorem Reps.normLaw (h : Reps L M t) : NormLaw L M t := by
  intro a z ha hz
  let f (w : ℂ) := translateProd L t a w - M.weierstrassP w * leadingCoeff L t a
  have hper (x w : ℂ) (hw : w ∈ M.lattice) : f (x + w) = f x := by
    have hp := h.reindex_prod (fun i => w + t i) (fun i => M.lattice.add_mem hw (h.mem i))
      (fun i j hij => h.unique i j (by simpa only [add_sub_add_left_eq_sub] using hij)) a x
    have hp' : translateProd L t a (x + w) = translateProd L t a x := by
      simpa only [translateProd, add_assoc] using hp
    exact congrArg₂ (· - ·) hp' (congrArg (· * leadingCoeff L t a)
      (M.weierstrassP_add_coe x ⟨w, hw⟩))
  have heven (x : ℂ) : f (-x) = f x := by
    have hp := h.reindex_prod (fun i => -t i) (fun i => M.lattice.neg_mem (h.mem i))
      (fun i j hij => h.unique j i (by simpa only [neg_sub_neg] using hij) |>.symm) a x
    have he (i : ι) : L.weierstrassP (-x + t i) = L.weierstrassP (x + -t i) := by
      rw [← L.weierstrassP_neg (-x + t i), neg_add, neg_neg]
    simp only [f, M.weierstrassP_neg, translateProd, he] at hp ⊢
    rw [hp]
  have han (x : ℂ) (hx : x ∉ M.lattice) : AnalyticAt ℂ f x :=
    (analyticAt_translateProd Finset.univ a x (fun i _ => h.shift hx i)).sub
      ((M.analyticOnNhd_weierstrassP x hx).mul (analyticAt_const ..))
  have hc := elliptic_const hper heven han (h.analyticAt_sq_mul_difference a) hz ha
  have hzero : translateProd L t a a = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : ι))
    simp [h.zero]
  change translateProd L t a z = (M.weierstrassP z - M.weierstrassP a) * leadingCoeff L t a
  simp only [f, hzero] at hc
  linear_combination hc

end TorsionFields.Combined
