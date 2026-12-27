import Universal.GermTaylorJets

noncomputable section
open Filter Finset Complex
open scoped Classical Topology
namespace TorsionFields.GermTaylor

variable {σ : Gal(ℂ/ℚ)} {k : ℕ}

/-- The order-n derivative has a finite rational binomial factor, even when c is
complex. The radius is immaterial: c may be arbitrarily large, or zero. -/
lemma binomial_deriv (a : ℚ) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ => (1 + c * w) ^ (a : ℂ)) 0 =
      ((n.factorial * Ring.choose a n : ℚ) : ℂ) * c ^ n := by
  let u : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have h : HasFPowerSeriesOnBall (fun x : ℂ => (1 + x) ^ (a : ℂ))
      (binomialSeries ℂ (a : ℂ)) (u 0) 1 := by
    rw [map_zero]
    exact one_add_cpow_hasFPowerSeriesOnBall_zero
  have h' := h.compContinuousLinearMap.factorial_smul 1 n
  have hc : ((Ring.choose a n : ℚ) : ℂ) = Ring.choose (a : ℂ) n :=
    Ring.map_choose (algebraMap ℚ ℂ) _ _
  refine h'.symm.trans ?_
  change n.factorial • binomialSeries ℂ (a : ℂ) n (fun _ => c * 1) = _
  rw [binomialSeries_apply]
  simp [List.ofFn_const, nsmul_eq_mul, hc, mul_assoc]

lemma mixed_binomial {f g : ℂ → ℂ → ℂ} {c d : ℂ → ℂ} (a : ℚ) (h : Jet σ 0 c d)
    (hf : ∀ X, f X =ᶠ[𝓝 0] fun w => (1 + c X * w) ^ (a : ℂ))
    (hg : ∀ X, g X =ᶠ[𝓝 0] fun w => (1 + d X * w) ^ (a : ℂ)) : Mixed σ f g := by
  have ha (b : ℂ) : AnalyticAt ℂ (fun w : ℂ => (1 + b * w) ^ (a : ℂ)) 0 :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (by simp)
  refine ⟨fun X => (ha _).congr (hf X).symm, fun X => (ha _).congr (hg X).symm, fun n => ?_⟩
  simp only [(hf _).iteratedDeriv_eq n, (hg _).iteratedDeriv_eq n, binomial_deriv]
  exact (Jet.const 0 (Aligned.rat σ _)).mul (h.pow n)

/-- Remove the rotated logarithm locally, without crossing its branch cut. -/
lemma bit_binomial : bit =ᶠ[𝓝 0] fun w : ℂ => (1 + (-2) * w) ^ (((1 / 2 : ℚ) : ℂ)) := by
  have ht : Tendsto (fun w : ℂ => 1 - 2*w) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun w : ℂ => 1 - 2*w) 0 by fun_prop).tendsto
  have harg := (continuousAt_arg one_mem_slitPlane).tendsto.comp ht
  have hI : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (arg 1) := by
    rw [arg_one]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by positivity)
  filter_upwards [harg.eventually hI, ht.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)]
    with w hw hn
  change -(Real.pi / 2) < arg (1 - 2*w) ∧ arg (1 - 2*w) < Real.pi / 2 at hw
  have hz := slitPlane_ne_zero hn
  have hlog : log (-I * (1 - 2*w)) = log (-I) + log (1 - 2*w) := by
    apply log_mul (neg_ne_zero.mpr I_ne_zero) hz
    rw [arg_neg_I]
    exact ⟨by linarith, by linarith⟩
  rw [bit, hlog, log_neg_I, show 1 + (-2) * w = 1 - 2*w by ring, cpow_def_of_ne_zero hz]
  push_cast
  congr 1
  ring

lemma bit_mixed (σ : Gal(ℂ/ℚ)) : Mixed σ (fun _ => bit) (fun _ => bit) := by
  have h : Aligned σ (-2) (-2) := by simpa using Aligned.int σ (-2)
  exact mixed_binomial (1/2) (Jet.const 0 h) (fun _ => bit_binomial) (fun _ => bit_binomial)

lemma root_binomial (p : Block k) (v : (ZMod p.m)ˣ) (X : ℂ) :
    (fun w => p.root X w v) =ᶠ[𝓝 0]
      fun w => (1 + p.arg X v * w) ^ (((1 / p.m : ℚ) : ℂ)) := by
  have ht : ContinuousAt (fun w => 1 + p.arg X v * w) 0 := by fun_prop
  filter_upwards [ht.eventually_ne (show 1 + p.arg X v * 0 ≠ 0 by simp)] with w hw
  rw [Block.root, mul_comm w, cpow_def_of_ne_zero hw]
  push_cast
  rw [div_eq_mul_inv, one_div]

/-- The only non-rational constants in a polynomial argument are roots of unity. -/
lemma principal_aligned (σ : Gal(ℂ/ℚ)) {m : ℕ} [NeZero m] (v : (ZMod m)ˣ) :
    Aligned σ (principal m ^ v.val.val)
      (principal m ^ (cyc m σ.toRingEquiv * v).val.val) := by
  have h : IsIntegral ℚ (principal m) :=
    ((principal_primitive m).isIntegral (NeZero.pos _)).tower_top
  refine ⟨h.isAlgebraic.pow _, ?_⟩
  rw [map_pow, Units.val_mul, ZMod.val_mul]
  have he : σ (principal m) = principal m ^ (cyc m σ.toRingEquiv).val.val :=
    cyc_spec σ.toRingEquiv (principal_primitive m).pow_eq_one
  rw [he, ← pow_mul]
  exact pow_eq_pow_mod _ (principal_primitive m).pow_eq_one

lemma arg_jet (σ : Gal(ℂ/ℚ)) (p : Block k) (v : (ZMod p.m)ˣ) :
    Jet σ 0 (fun X => p.arg X v) (fun X => p.arg X (cyc p.m σ.toRingEquiv * v)) := by
  unfold Block.arg Block.eval
  apply Jet.div_const
  · apply Jet.sum
    intro i _
    apply Jet.sum
    intro j _
    exact ((Jet.const 0 (Aligned.int σ _)).mul ((Jet.id (Aligned.zero σ)).pow _)).mul
      (Jet.const 0 ((principal_aligned σ v).pow _))
  · simpa using (Aligned.nat σ 8).pow k

lemma root_mixed (σ : Gal(ℂ/ℚ)) (p : Block k) (v : (ZMod p.m)ˣ) :
    Mixed σ (fun X w => p.root X w v) (fun X w => p.root X w (cyc p.m σ.toRingEquiv * v)) :=
  mixed_binomial (1 / p.m) (arg_jet σ p v) (root_binomial p v) (root_binomial p _)

/-- Multiplication by the cyclotomic character permutes the factors and transports
index a to ca. The integer exponent is unchanged, not merely congruent modulo m. -/
lemma R_mixed (σ : Gal(ℂ/ℚ)) (p : Block k) (a : ZMod p.m) :
    Mixed σ (fun X w => p.R X w a) (fun X w => p.R X w ((cyc p.m σ.toRingEquiv).val * a)) := by
  let c := cyc p.m σ.toRingEquiv
  have he (v : (ZMod p.m)ˣ) : c.val * a * (c*v)⁻¹.val = a * v⁻¹.val := by
    rw [mul_comm c.val, mul_assoc, ← Units.val_mul, mul_inv_rev, mul_comm v⁻¹,
      ← mul_assoc, mul_inv_cancel, one_mul]
  have hr (X w : ℂ) : p.R X w (c.val * a) =
      ∏ v : (ZMod p.m)ˣ, p.root X w (c*v) ^ (a * v⁻¹.val).val := by
    unfold Block.R Hilbert12.Circular.R
    symm
    apply Fintype.prod_equiv (Equiv.mulLeft c)
    intro v
    change _ = p.root X w (c*v) ^ (c.val * a * (c*v)⁻¹.val).val
    rw [he]
  change Mixed σ _ (fun X w => p.R X w (c.val * a))
  simp only [hr]
  unfold Block.R Hilbert12.Circular.R
  apply Mixed.prod
  exact fun v _ => (root_mixed σ p v).pow _

lemma C_mixed (σ : Gal(ℂ/ℚ)) (p : Block k) : Mixed σ p.C p.C := by
  let c := cyc p.m σ.toRingEquiv
  have he : p.C = fun X w => (∑ a : ZMod p.m, p.R X w (c.val * a)) / (p.m : ℂ) := by
    funext X w
    unfold Block.C
    congr 1
    symm
    exact Fintype.sum_equiv (Units.mulLeft c) _ _ fun a => rfl
  conv_rhs => rw [he]
  unfold Block.C
  apply Mixed.div_const _ (Aligned.nat σ _)
  apply Mixed.sum
  exact fun a _ => R_mixed σ p a

lemma B_mixed (σ : Gal(ℂ/ℚ)) (k : ℕ) : Mixed σ (B k) (B k) := by
  unfold B
  apply Mixed.mul
  · exact (Mixed.const (Aligned.one σ)).add (bit_mixed σ)
  · apply Mixed.pow
    apply Mixed.div_const _ (Aligned.nat σ _)
    apply Mixed.sum
    exact fun p _ => C_mixed σ p

end TorsionFields.GermTaylor
