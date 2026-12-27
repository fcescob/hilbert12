import Universal.PhaseOrbitBasic
import Universal.ConeBasic

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

lemma eps_sq (σ : RingAut ℂ) : eps σ ^ 2 = 1 := by
  rw [eps, div_pow, ← map_pow, I_sq, map_neg, map_one, div_self (neg_ne_zero.mpr one_ne_zero)]

lemma norm_eps (σ : RingAut ℂ) : ‖eps σ‖ = 1 :=
  norm_eq_one_of_pow_eq_one (eps_sq σ) (by decide)

lemma map_I (σ : RingAut ℂ) : σ I = eps σ * I := (div_mul_cancel₀ _ I_ne_zero).symm

def epsHom : RingAut ℂ →* ℂ where
  toFun := eps
  map_one' := div_self I_ne_zero
  map_mul' σ τ := by
    have h : σ (eps τ) = eps τ := by
      rcases sq_eq_one_iff.mp (eps_sq τ) with e | e <;> simp [e]
    rw [eps, RingAut.mul_apply, map_I τ, map_mul, h, mul_div_assoc, mul_comm]
    rfl

@[simp] lemma epsHom_apply (σ : RingAut ℂ) : epsHom σ = eps σ := rfl

variable {k : ℕ}

lemma Block.root_ne_zero (p : Block k) (X w : ℂ) (v : (ZMod p.m)ˣ) : p.root X w v ≠ 0 :=
  exp_ne_zero _

lemma Block.radicand_ne_zero (p : Block k) {X : ℂ} (hx : ‖X‖ < 1) (v : (ZMod p.m)ˣ) :
    1 + p.arg X v ≠ 0 := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  have h : ‖p.arg X v‖ < 1 := (norm_arg p hx v).trans_lt (by
    rw [div_lt_iff₀ (by positivity), one_mul]
    have hc : (2 : ℝ)^3 ≤ (k : ℝ)^3 := by gcongr
    linarith)
  intro he
  have ha : p.arg X v = -1 := by linear_combination he
  rw [ha, norm_neg, norm_one] at h
  exact lt_irrefl _ h

lemma Block.root_pow (p : Block k) {X : ℂ} (hx : ‖X‖ < 1) (v : (ZMod p.m)ˣ) :
    p.root X 1 v ^ p.m = 1 + p.arg X v := by
  rw [Block.root, one_mul, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p.m)),
    exp_log (p.radicand_ne_zero hx v)]

/-- The arithmetic action is on polynomial evaluations, not on logarithms. -/
lemma Block.map_arg (p : Block k) (X : ℂ) (σ : RingAut ℂ) (v : (ZMod p.m)ˣ) :
    σ (p.arg X v) = p.arg (σ X) (cyc p.m σ * v) := by
  have hζ := cyc_pow σ (principal_primitive p.m).pow_eq_one v.val
  unfold Block.arg Block.eval
  simp only [map_div₀, map_sum, map_mul, map_intCast, Units.val_mul]
  refine congrArg₂ (· / ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) ?_
  · rw [map_pow, map_pow, hζ]
  · rw [map_pow, map_ofNat]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

include hx in
lemma Block.map_root_pow (p : Block k) (σ : Gal(ℂ/K)) (v : (ZMod p.m)ˣ) :
    σ (p.root (algebraMap K ℂ x) 1 v ^ p.m) =
      p.root (algebraMap K ℂ x) 1 (cyc p.m σ.toRingEquiv * v) ^ p.m := by
  rw [p.root_pow hx, p.root_pow hx, map_add, map_one]
  have ha := p.map_arg (algebraMap K ℂ x) σ.toRingEquiv v
  rw [show σ.toRingEquiv (algebraMap K ℂ x) = algebraMap K ℂ x from σ.commutes x] at ha
  exact congrArg (1 + ·) ha

/-- Character of an individual literal grid block. -/
def Block.phaseHom (p : Block k) : Gal(ℂ/K) →* ℂ :=
  phaseOfHom K (p.root_ne_zero _ 1) (p.map_root_pow x hx)

@[simp] lemma Block.phaseHom_apply (p : Block k) (σ : Gal(ℂ/K)) :
    p.phaseHom x hx σ = p.phase (algebraMap K ℂ x) σ.toRingEquiv := rfl

include hx in
lemma Block.phase_pow (p : Block k) (σ : Gal(ℂ/K)) :
    p.phase (algebraMap K ℂ x) σ.toRingEquiv ^ p.m = 1 :=
  phaseOf_pow (p.root_ne_zero _ 1) σ.toRingEquiv (p.map_root_pow x hx σ)

include hx in
lemma Block.norm_phase (p : Block k) (σ : Gal(ℂ/K)) :
    ‖p.phase (algebraMap K ℂ x) σ.toRingEquiv‖ = 1 :=
  norm_eq_one_of_pow_eq_one (p.phase_pow x hx σ) (NeZero.ne p.m)

include hx in
theorem Block.map_R (p : Block k) (σ : Gal(ℂ/K)) (a : ZMod p.m) :
    σ (p.R (algebraMap K ℂ x) 1 a) =
      p.phase (algebraMap K ℂ x) σ.toRingEquiv ^ ((cyc p.m σ.toRingEquiv).val * a).val *
      p.R (algebraMap K ℂ x) 1 ((cyc p.m σ.toRingEquiv).val * a) :=
  ((phaseOf_descent K (p.root_ne_zero _ 1) (p.map_root_pow x hx)).2 σ).1 a

include hx in
theorem Block.map_C (p : Block k) (σ : Gal(ℂ/K)) :
    σ (p.C (algebraMap K ℂ x) 1) =
      (∑ a : ZMod p.m, p.phase (algebraMap K ℂ x) σ.toRingEquiv ^ a.val *
        p.R (algebraMap K ℂ x) 1 a) / (p.m : ℂ) := by
  rw [Block.C, map_div₀, map_natCast]
  exact congrArg (· / (p.m : ℂ))
    (((phaseOf_descent K (p.root_ne_zero _ 1) (p.map_root_pow x hx)).2 σ).2)

/-- The word character is the product of the sign and the letter characters. -/
def modeHom (u : Word k) : Gal(ℂ/K) →* ℂ :=
  ((epsHom.comp (lifted K)) ^ u.1.val * ∏ j, (u.2 j).1.phaseHom x hx ^ (u.2 j).2.val).copy
    (fun σ => mode (algebraMap K ℂ x) u σ.toRingEquiv) (by
      funext σ
      simp only [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
        Block.phaseHom_apply]
      rfl)

@[simp] lemma modeHom_apply (u : Word k) (σ : Gal(ℂ/K)) :
    modeHom x hx u σ = mode (algebraMap K ℂ x) u σ.toRingEquiv := rfl

include hx in
lemma norm_mode (u : Word k) (σ : Gal(ℂ/K)) : ‖mode (algebraMap K ℂ x) u σ.toRingEquiv‖ = 1 := by
  simp only [mode, norm_mul, norm_prod, norm_pow, norm_eps, Block.norm_phase x hx, one_pow,
    prod_const_one, one_mul]

private def letterTerm (X : ℂ) (σ : RingAut ℂ) (a : Letter k) : ℂ :=
  a.1.R X 1 a.2 / (a.1.m : ℂ) / (Fintype.card (Block k) : ℂ) * a.1.phase X σ ^ a.2.val

include hx in
private lemma map_block_mean (k : ℕ) (σ : Gal(ℂ/K)) :
    σ ((∑ p : Block k, p.C (algebraMap K ℂ x) 1) / (Fintype.card (Block k) : ℂ)) =
      ∑ a : Letter k, letterTerm (algebraMap K ℂ x) σ.toRingEquiv a := by
  rw [map_div₀, map_sum, map_natCast, sum_div, Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [p.map_C x hx, sum_div, sum_div]
  refine sum_congr rfl fun a _ => ?_
  dsimp only [letterTerm]
  ring

include hx in
/-- Expand the orbit in the literal words, before collecting equal modes. -/
theorem B_orbit (k : ℕ) (σ : Gal(ℂ/K)) :
    σ (B k (algebraMap K ℂ x) 1) = ∑ u : Word k,
      weight (algebraMap K ℂ x) u * mode (algebraMap K ℂ x) u σ.toRingEquiv := by
  have hbit : σ (1 + bit 1) = ∑ e : Fin 2, I ^ e.val * eps σ.toRingEquiv ^ e.val := by
    rw [bit_one, map_add, map_one, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_comm I]
    exact congrArg (1 + ·) (map_I σ.toRingEquiv)
  let f : Letter k → ℂ := letterTerm (algebraMap K ℂ x) σ.toRingEquiv
  have hpow : (∑ a, f a) ^ k = ∑ v : Fin k → Letter k, ∏ j, f (v j) := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (κ := fun _ : Fin k => Letter k) fun _ a => f a)
  rw [B, map_mul, map_pow, hbit, map_block_mean x hx, hpow, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [f, letterTerm, mode, weight, prod_mul_distrib]
  ring

lemma Block.arg_isIntegral (p : Block k) (v : (ZMod p.m)ˣ) :
    IsIntegral K (p.arg (algebraMap K ℂ x) v) := by
  have hζ : IsIntegral K (principal p.m) := by
    apply IsIntegral.of_pow (NeZero.pos p.m)
    rw [(principal_primitive p.m).pow_eq_one]
    exact isIntegral_one
  have h8 : IsIntegral K (8 : ℂ) := by simpa using (isIntegral_natCast (R := K) (B := ℂ) 8)
  rw [Block.arg, Block.eval, div_eq_mul_inv]
  refine IsIntegral.mul (IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_) (h8.pow _).inv
  exact ((isIntegral_intCast _).mul (isIntegral_algebraMap.pow _)).mul ((hζ.pow _).pow _)

include hx in
lemma Block.root_isIntegral (p : Block k) (v : (ZMod p.m)ˣ) :
    IsIntegral K (p.root (algebraMap K ℂ x) 1 v) := by
  apply IsIntegral.of_pow (NeZero.pos p.m)
  rw [p.root_pow hx]
  exact isIntegral_one.add (p.arg_isIntegral x v)

include hx in
lemma Block.R_isIntegral (p : Block k) (a : ZMod p.m) :
    IsIntegral K (p.R (algebraMap K ℂ x) 1 a) :=
  IsIntegral.prod _ fun v _ => (p.root_isIntegral x hx v).pow _

include hx in
lemma Block.C_isIntegral (p : Block k) : IsIntegral K (p.C (algebraMap K ℂ x) 1) := by
  rw [Block.C, div_eq_mul_inv]
  exact (IsIntegral.sum _ fun a _ => p.R_isIntegral x hx a).mul (isIntegral_natCast _).inv

include hx in
theorem isAlgebraic_B (k : ℕ) : IsAlgebraic K (B k (algebraMap K ℂ x) 1) := by
  have hi : IsIntegral K I := by
    apply IsIntegral.of_pow (show 0 < 4 by decide)
    rw [I_pow_four]
    exact isIntegral_one
  rw [B, bit_one, div_eq_mul_inv]
  exact ((isIntegral_one.add hi).mul (((IsIntegral.sum _ fun p _ =>
    p.C_isIntegral x hx).mul (isIntegral_natCast _).inv).pow k)).isAlgebraic

end TorsionFields
