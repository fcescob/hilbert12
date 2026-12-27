import Universal.Analytic
import Universal.TaylorArithmeticJets

/-! Taylor arithmetic at (0,1,0). Each block uses one polynomial variable for
its own root of unity; reduction to rationals takes place *before* blocks of
different orders are combined. -/

noncomputable section
open Finset
open scoped Polynomial
namespace TorsionFields
namespace Taylor

/-- Construct the cyclotomic polynomial by monic long division, starting with
`X ^ m - 1`. Only proper divisors are used in recursive calls. -/
def phi (m : ℕ) : ℚ[X] :=
  if m = 0 then 1 else
    (Polynomial.X ^ m - 1) /ₘ (∏ d ∈ m.properDivisors.attach, phi d.val)
termination_by m
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

variable {l : ℕ}

/-- Table in X for a polynomial argument. `Polynomial.X` here stands for ζₘ. -/
def argument (p : Block l) (v : (ZMod p.m)ˣ) : ℕ → ℚ[X] :=
  scale (Polynomial.C ((8 ^ l : ℚ)⁻¹)) (∑ i, ∑ j,
    mul (scale (p.num i j : ℚ[X]) (power (fun n => if n = 1 then 1 else 0) i.val))
      (const ((Polynomial.X ^ v.val.val) ^ j.val)))

local instance unitsOrder (m : ℕ) [NeZero m] : LinearOrder (ZMod m)ˣ :=
  LinearOrder.lift' (fun v : (ZMod m)ˣ => v.val.val)
    (fun _ _ h => Units.ext (ZMod.val_injective m h))

/-- The unreduced block average in the polynomial variable. -/
def rawBlock (p : Block l) : ℕ → ℕ → ℚ[X] :=
  scale₂ (Polynomial.C (p.m : ℚ)⁻¹) (∑ a : ZMod p.m,
    product mul₂ (const₂ 1) univ fun v : (ZMod p.m)ˣ =>
      power₂ (binomial (1 / p.m) (argument p v)) (a * v⁻¹.val).val)

def block (p : Block l) (k i : ℕ) : ℚ :=
  (rawBlock p k i %ₘ phi p.m).coeff 0

def amplitude (l : ℕ) : ℕ → ℕ → ℚ :=
  mul₂ (const₂ 1 + binomial (1/2) (const (-2)))
    (power₂ (scale₂ (Fintype.card (Block l) : ℚ)⁻¹ (∑ p : Block l, block p)) l)

def weight (l : ℕ) : ℕ → ℚ :=
  product mul (const 1) (Ico 1 l) fun r =>
    mul (const 1 - falling r) (const 1 - falling (-r))

def level (j l : ℕ) : ℕ → ℕ → ℚ :=
  if 2 ≤ l then
    scale₂ (1 / (Nat.factorial (2*l^2) : ℚ) * weight l j) (amplitude l)
  else const₂ 0

def table (j : ℕ) : ℕ → ℕ → ℚ :=
  const₂ (const 2 j + falling 1 j) + ∑ l ∈ range (j/2 + 2), level j l

open Polynomial (aeval cyclotomic)

lemma phi_eq (m : ℕ) : phi m = cyclotomic m ℚ := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [phi]
    split
    · subst m; simp
    · rename_i hm
      have hp : (∏ d ∈ m.properDivisors.attach, phi d.val) =
          ∏ d ∈ m.properDivisors, cyclotomic d ℚ := by
        rw [← Finset.prod_attach m.properDivisors (fun d => cyclotomic d ℚ)]
        exact prod_congr rfl fun d _ => ih _ (Nat.mem_properDivisors.mp d.property).2
      rw [hp, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hm),
        ← Nat.cons_self_properDivisors hm, Finset.prod_cons, mul_comm]
      exact Polynomial.mul_divByMonic_cancel_left _
        (Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℚ)

/-- A rational evaluation has constant remainder. The rational witness is
used only to prove correctness, not to define the output. -/
lemma reduce_eq {m : ℕ} [NeZero m] (P : ℚ[X]) {z : ℂ}
    (he : aeval (principal m) P = z) (hr : ∃ r : ℚ, (r : ℂ) = z) :
    ((P %ₘ phi m).coeff 0 : ℂ) = z := by
  obtain ⟨r, rfl⟩ := hr
  have hm := NeZero.pos m
  have hd : cyclotomic m ℚ ∣ P - Polynomial.C r := by
    rw [(principal_primitive m).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hm)]
    apply minpoly.dvd
    rw [map_sub, Polynomial.aeval_C, he, eq_ratCast, sub_self]
  have hmon := Polynomial.cyclotomic.monic m ℚ
  have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hd
  rw [Polynomial.sub_modByMonic, sub_eq_zero,
    (Polynomial.modByMonic_eq_self_iff hmon).mpr
      (Polynomial.degree_C_le.trans_lt (Polynomial.degree_cyclotomic_pos m ℚ hm))] at hrem
  rw [phi_eq, hrem, Polynomial.coeff_C_zero]

lemma argument_spec (p : Block l) (v : (ZMod p.m)ˣ) :
    Jet (aeval (principal p.m)) 0 (argument p v) (fun x => p.arg x v) := by
  unfold argument Block.arg Block.eval
  simp only [div_eq_inv_mul]
  apply Jet.scaled
  · apply Jet.sum
    intro i _
    apply Jet.sum
    intro j _
    apply Jet.times
    · exact ((Jet.variable_zero _).pow _).scaled (map_intCast _ _)
    · apply Jet.constant
      simp
  · simp

lemma rawBlock_spec (p : Block l) : Mixed (aeval (principal p.m)) (rawBlock p) p.C := by
  unfold Block.C
  simp only [div_eq_inv_mul]
  unfold rawBlock
  apply Mixed.scaled
  · apply Mixed.sum
    intro a _
    unfold Block.R Hilbert12.Circular.R
    apply Mixed.prod
    intro v
    apply Mixed.pow
    exact Mixed.of_binomial _ (argument_spec p v) (GermTaylor.root_binomial p v)
  · simp

lemma block_spec (p : Block l) : Mixed (Algebra.ofId ℚ ℂ) (block p) p.C := by
  have h := rawBlock_spec p
  refine ⟨h.analytic, fun k => ⟨(h.coeff k).analytic, fun i => ?_⟩⟩
  have ha (σ : Gal(ℂ/ℚ)) := ((GermTaylor.C_mixed σ p).coeff k).coeff i
  exact reduce_eq _ ((h.coeff k).coeff i) (rational_fixed _ (ha 1).alg fun σ => (ha σ).map)

lemma amplitude_spec (l : ℕ) : Mixed (Algebra.ofId ℚ ℂ) (amplitude l) (B l) := by
  unfold amplitude B
  apply Mixed.times
  · apply Mixed.add (Mixed.constant (map_one _))
    exact Mixed.of_binomial (c := fun _ => -2) (1/2) (Jet.constant (by simp))
      (fun _ => GermTaylor.bit_binomial)
  · apply Mixed.pow
    simp only [div_eq_inv_mul]
    apply Mixed.scaled
    · exact Mixed.sum fun p _ => block_spec p
    · simp

lemma zpow_spec (m : ℤ) : Jet (Algebra.ofId ℚ ℂ) 1 (falling m) (fun q => q ^ m) := by
  refine ⟨analyticAt_id.zpow one_ne_zero, fun n => ?_⟩
  have h := iteratedDerivWithin_zpow m n isOpen_univ (Set.mem_univ (1 : ℂ))
  simp only [iteratedDerivWithin_univ, one_zpow, mul_one] at h
  rw [h]
  simp [falling]

lemma weight_spec (l : ℕ) : Jet (Algebra.ofId ℚ ℂ) 1 (weight l) (fun q => W q l) := by
  unfold weight W
  apply Jet.prod
  intro r
  have h := Jet.constant (z := 1) (map_one (Algebra.ofId ℚ ℂ))
  simpa only [Int.cast_natCast, Int.cast_neg, zpow_neg, zpow_natCast] using
    (h.sub (zpow_spec r)).times (h.sub (zpow_spec (-r)))

lemma level_spec (j l : ℕ) : Mixed (Algebra.ofId ℚ ℂ) (level j l) (GermTaylor.level j l) := by
  unfold level GermTaylor.level
  split_ifs
  · apply (amplitude_spec l).scaled
    rw [map_mul, (weight_spec l).coeff j]
    unfold d Hilbert12.TorsionSeparation.factorialCoeff
    simp
  · exact Mixed.constant (map_zero _)

lemma table_spec (j : ℕ) : Mixed (Algebra.ofId ℚ ℂ) (table j) (GermTaylor.finitePart j) := by
  unfold table GermTaylor.finitePart
  apply Mixed.add
  · have hq : Jet (Algebra.ofId ℚ ℂ) 1 (falling 1) (fun q => q) := by simpa using zpow_spec 1
    have h2 : (Algebra.ofId ℚ ℂ) 2 = 2 := by simp
    exact Mixed.constant (((Jet.constant h2).add hq).coeff j)
  · exact Mixed.sum fun l _ => level_spec j l

end Taylor

/-- The normalized coefficient of Xⁱ(q−1)ʲwᵏ, calculated by finite rational
operations on the grid, with levels at most `j/2 + 1`. -/
def taylorCoefficient (i j k : ℕ) : ℚ :=
  Taylor.table j k i / ((i.factorial : ℚ) * j.factorial * k.factorial)

/-- The finite rational calculation gives the mixed Taylor coefficient of the
actual analytic germ, in the derivative order of `AnalyticConclusion.rational`. -/
theorem taylorArithmetic (i j k : ℕ) :
    algebraMap ℚ ℂ (taylorCoefficient i j k) =
    iteratedDeriv i (fun X => iteratedDeriv k (fun w => iteratedDeriv j
      (fun q => germ X q w) 1) 0) 0 / ((i.factorial : ℂ) * j.factorial * k.factorial) := by
  rw [GermTaylor.mixed_deriv_finite summableLocallyUniformlyOn_term, taylorCoefficient,
    map_div₀, map_mul, map_mul, map_natCast, map_natCast, map_natCast]
  exact congrArg (· / ((i.factorial : ℂ) * j.factorial * k.factorial))
    (((Taylor.table_spec j).coeff k).coeff i)

#print axioms taylorArithmetic
end TorsionFields
