import Universal.HolomorphicBounds
import Universal.HolomorphicSeries

noncomputable section
open Complex Finset Metric
open scoped Classical
namespace TorsionFields

section Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : E} {X q w : E → ℂ} {k : ℕ}

private lemma analytic_arg (p : Block k) (v : (ZMod p.m)ˣ) (hX : AnalyticAt ℂ X z) :
    AnalyticAt ℂ (fun t => p.arg (X t) v) z := by
  unfold Block.arg Block.eval
  apply AnalyticAt.div_const
  refine univ.analyticAt_fun_sum fun i _ => univ.analyticAt_fun_sum fun j _ => ?_
  exact (analyticAt_const.mul (hX.pow i.val)).mul analyticAt_const

private lemma analytic_C (p : Block k) (hX : AnalyticAt ℂ X z) (hw : AnalyticAt ℂ w z)
    (hx : ‖X z‖ < 1) (hs : ‖w z‖ < 2) : AnalyticAt ℂ (fun t => p.C (X t) (w t)) z := by
  unfold Block.C Block.R Hilbert12.Circular.R
  apply AnalyticAt.div_const
  refine univ.analyticAt_fun_sum fun a _ => univ.analyticAt_fun_prod fun v _ => ?_
  apply AnalyticAt.pow
  have h : AnalyticAt ℂ (fun t => 1 + w t * p.arg (X t) v) z :=
    analyticAt_const.add (hw.mul (analytic_arg p v hX))
  exact (h.clog (arg_mem_slitPlane p hx hs v)).div_const.cexp

private lemma analytic_B (k : ℕ) (hX : AnalyticAt ℂ X z) (hw : AnalyticAt ℂ w z)
    (hx : ‖X z‖ < 1) (hs : w z ∈ slit) : AnalyticAt ℂ (fun t => B k (X t) (w t)) z := by
  unfold B
  apply AnalyticAt.mul (analyticAt_const.add ((analyticAt_bit hs).comp hw))
  apply AnalyticAt.pow
  apply AnalyticAt.div_const
  exact univ.analyticAt_fun_sum (fun p _ => analytic_C p hX hw hx hs.1)

private lemma analytic_W (k : ℕ) (hq : AnalyticAt ℂ q z) (h0 : q z ≠ 0) :
    AnalyticAt ℂ (fun t => W (q t) k) z := by
  unfold W
  refine (Ico 1 k).analyticAt_fun_prod fun j _ => ?_
  exact (analyticAt_const.sub (hq.pow j)).mul
    (analyticAt_const.sub ((hq.pow j).inv (pow_ne_zero j h0)))

end Terms

theorem analyticOnNhd_term (k : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × ℂ => term k z.1 z.2.1 z.2.2) domain := by
  intro z hz
  by_cases hk : 2 ≤ k
  · simp only [term, ite_eq_left hk]
    have hq : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) z := analyticAt_fst.comp analyticAt_snd
    have hw : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) z := analyticAt_snd.comp analyticAt_snd
    exact (analyticAt_const.mul (analytic_W k hq hz.2.1)).mul
      (analytic_B k analyticAt_fst hw hz.1 hz.2.2)
  · simp only [term, ite_eq_right hk]
    exact analyticAt_const

theorem analyticOnNhd_germ :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × ℂ => germ z.1 z.2.1 z.2.2) domain := by
  intro z hz
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_domain.mem_nhds hz)
  obtain ⟨u, hu, hb⟩ := term_majorant_compact (isCompact_closedBall z R) hsub
  have hq : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hs := analyticAt_tsum_of_ball_bound hR hu
    (fun k => (analyticOnNhd_term k).mono (ball_subset_closedBall.trans hsub))
    (fun k t ht => hb k t (ball_subset_closedBall ht))
  exact (analyticAt_const.add hq).add hs

theorem analyticOnNhd_F :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => F z.1 z.2) {z | ‖z.1‖ < 1 ∧ z.2 ≠ 0} := by
  intro z hz
  have h : AnalyticAt ℂ (fun t : ℂ × ℂ => (t.1, t.2, (1 : ℂ))) z :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  exact (analyticOnNhd_germ (z.1, z.2, 1) ⟨hz.1, hz.2, one_mem_slit⟩).comp_of_eq h rfl

theorem analyticOnNhd_F_right {X : ℂ} (hx : ‖X‖ < 1) :
    AnalyticOnNhd ℂ (F X) {q | q ≠ 0} := by
  intro q hq
  have h : AnalyticAt ℂ (fun t : ℂ => (X, t)) q := analyticAt_const.prod analyticAt_id
  exact (analyticOnNhd_F (X, q) ⟨hx, hq⟩).comp h

theorem analyticOnNhd_F_exp {X : ℂ} (hx : ‖X‖ < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => F X (exp (2 * Real.pi * I * z))) Set.univ := by
  intro z _
  have h : AnalyticAt ℂ (fun t : ℂ => exp (2 * Real.pi * I * t)) z :=
    (analyticAt_const.mul analyticAt_id).cexp
  exact (analyticOnNhd_F_right hx _ (exp_ne_zero _)).comp_of_eq h rfl

theorem periodic_F_exp (X : ℂ) :
    Function.Periodic (fun z : ℂ => F X (exp (2 * Real.pi * I * z))) 1 := by
  intro z
  dsimp only
  rw [mul_add, mul_one, exp_periodic]

end TorsionFields
