import Universal.LargeSpectrum

/-! The infinite diagonal series in §6, including the terms of index greater
than the torsion order. No automorphism acts on a nonterminating series. -/
noncomputable section
namespace TorsionFields.Fourier
open Finset Complex
open scoped Classical
open Hilbert12.TorsionSeparation (factorialCoeff_decay)

lemma sum_levels {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ k ∈ range (n+1), (if 2 ≤ k then f k else 0) = ∑ k : Levels n, f k.val := by
  rw [← sum_filter, sum_coe_sort]
  congr 1
  ext k
  simp only [mem_filter,mem_range,mem_Icc]
  omega

def cost (k : ℕ) := if 2 ≤ k then 3 * d k * k * 4 ^ (k-1) else 0

lemma cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  unfold cost
  split
  next h => have := factorialCoeff_decay.pos _ h; positivity
  exact le_rfl

lemma cost_le (n : ℕ) : ∑ k ∈ range n, cost k ≤ 3/4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    by_cases hn : 2 ≤ n
    · unfold cost
      rw [sum_levels]
      exact mixed_cost_le hn
    · rw [sum_eq_zero]
      · norm_num
      · intro k hk
        rw [mem_range] at hk
        exact ite_eq_right (by omega)

lemma cost_summable : Summable cost := summable_of_sum_range_le cost_nonneg cost_le
lemma total_lt : 1 + ∑' k, cost k < 2 := by
  linarith only [Real.tsum_le_of_sum_range_le cost_nonneg cost_le]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (χ : Gal(ℂ/K) → ℂ)
  {k n J D : ℕ}

def matchWeight (u : Word k) : ℂ :=
  if ∀ σ : Gal(ℂ/K), χ σ = mode (algebraMap K ℂ x) u σ.toRingEquiv
  then weight (algebraMap K ℂ x) u else 0

def blockCoefficient (k : ℕ) := ∑ u : Word k, matchWeight x χ u

def diagonal (k : ℕ) : ℂ :=
  if 2 ≤ k then (d k : ℂ) * blockCoefficient x χ k * Wct k else 0

def initial : ℂ := if ∀ σ, χ σ = 1 then 2 else 0

def asymptoticConstant : ℂ := initial χ + ∑' k, diagonal x χ k

variable {x} (hx : ‖algebraMap K ℂ x‖ < 1)

include hx in
lemma block_norm (hk : 2 ≤ k) : ‖blockCoefficient x χ k‖ ≤ 3 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (weight_sum hk hx))
  intro u _
  unfold matchWeight
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

include hx in
lemma block_nonneg (hk : 2 ≤ k) : 0 ≤ l (blockCoefficient x χ k) := by
  rw [blockCoefficient,l, re_sum, im_sum, ← sum_add_distrib]
  refine sum_nonneg fun u _ => ?_
  change 0 ≤ l (matchWeight x χ u)
  unfold matchWeight
  split
  · exact (weight_pos hk hx _).le
  · simp [l]

include hx in
lemma block_lower (hk : 2 ≤ k) (hm : Occurs x k χ) :
    1 / (2 * ((k:ℝ) * Fintype.card (Block k))^k) ≤ l (blockCoefficient x χ k) := by
  obtain ⟨u,hu⟩ := hm
  rw [blockCoefficient, l, re_sum, im_sum, ← sum_add_distrib]
  apply le_trans _ (single_le_sum (f := fun a => l (matchWeight x χ a)) ?_ (mem_univ u))
  · rw [matchWeight,ite_eq_left hu]
    exact weight_lower hk hx u
  · intro a _
    unfold matchWeight
    split
    · exact (weight_pos hk hx _).le
    · simp [l]

include hx in
theorem block_ne_zero_iff (hk : 2 ≤ k) : blockCoefficient x χ k ≠ 0 ↔ Occurs x k χ := by
  constructor
  · intro h
    by_contra hn
    exact h (sum_eq_zero fun u _ => ite_eq_right fun hu => hn ⟨u,hu⟩)
  · intro h hz
    have hl := block_lower χ hx hk h
    have hcard := card_pos hk
    simp only [hz,l,zero_re,zero_im,add_zero] at hl
    exact (not_lt.mpr hl) (by positivity)

include hx in
lemma diagonal_bound (k : ℕ) {b : ℝ} (h : 2 ≤ k → 1 ≤ b * k) :
    ‖diagonal x χ k‖ ≤ b * cost k := by
  unfold diagonal cost
  split
  next hk =>
    have hd := (factorialCoeff_decay.pos _ hk).le
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,Complex.norm_natCast]
    calc
      _ ≤ d k * 3 * 4^(k-1) := by gcongr; exact block_norm χ hx hk; exact (Wct_real_bounds k).2
      _ ≤ d k * 3 * 4^(k-1) * (b*k) := le_mul_of_one_le_right (by positivity) (h hk)
      _ = _ := by ring
  · simp

include hx in
lemma summable_diagonal : Summable (diagonal x χ) := by
  refine Summable.of_norm_bounded cost_summable fun k => ?_
  simpa only [one_mul] using diagonal_bound χ hx k (b := 1) fun hk => by
    rw [one_mul]; exact_mod_cast (show 1 ≤ k by omega)

include hx in
lemma limit_lower (hJ : 2 ≤ J) (ho : Occurs x J χ) : margin J ≤ l (asymptoticConstant x χ) := by
  have he (k : ℕ) (hk : 2 ≤ k) : l (diagonal x χ k) =
      d k * l (blockCoefficient x χ k) * Wct k := by
    simp [diagonal, hk, l, mul_add, add_mul]
  have hn (k : ℕ) : 0 ≤ l (diagonal x χ k) := by
    by_cases hk : 2 ≤ k
    · rw [he k hk]
      exact mul_nonneg (mul_nonneg (factorialCoeff_decay.pos _ hk).le
        (block_nonneg χ hx hk)) (Nat.cast_nonneg _)
    · simp [diagonal,hk,l]
  have hs := summable_diagonal χ hx
  have ht := (Complex.hasSum_re hs.hasSum).add (Complex.hasSum_im hs.hasSum)
  have hi : 0 ≤ l (initial χ) := by unfold initial; split <;> norm_num [l]
  have hsum : l (diagonal x χ J) ≤ l (∑' k, diagonal x χ k) :=
    (ht.summable.le_tsum J (fun k _ => hn k)).trans_eq ht.tsum_eq
  rw [asymptoticConstant, show ∀ a b, l (a+b) = l a + l b by intros; simp [l]; ring]
  refine le_add_of_nonneg_of_le hi (le_trans ?_ hsum)
  rw [he J hJ,margin]
  have hd := (factorialCoeff_decay.pos _ hJ).le
  simpa only [mul_one,mul_one_div] using mul_le_mul
    (mul_le_mul_of_nonneg_left (block_lower χ hx hJ ho) hd) (Wct_real_bounds J).1
    zero_le_one (mul_nonneg hd (block_nonneg χ hx hJ))

variable {L : IntermediateField K ℂ} [Normal K L] [NeZero n] {R : Type} [CommGroup R] [Fintype R]
  (M : Model x L n R) (ψ : R →* ℂ) (he : ∀ σ, χ σ = ψ (M.read σ))

include he in
omit [Fintype R] in
lemma mode_eq_iff (k : Levels n) (u : Word k.val) :
    M.modeAt k u = ψ ↔ ∀ σ : Gal(ℂ/K), χ σ = mode (algebraMap K ℂ x) u σ.toRingEquiv := by
  refine ⟨fun h σ => by rw [he,← M.mode_read,h], fun h => MonoidHom.ext fun g => ?_⟩
  obtain ⟨σ,rfl⟩ := M.onto g
  rw [M.mode_read,← he,h]

include he in
lemma constantTerm_eq : M.constantTerm ψ = initial χ + ∑ k ∈ range (n+1), diagonal x χ k := by
  have hi : ψ = 1 ↔ ∀ σ, χ σ = 1 := by
    refine ⟨fun h σ => by rw [he,h]; rfl,fun h => MonoidHom.ext fun g => ?_⟩
    obtain ⟨σ,rfl⟩ := M.onto g
    exact (he σ).symm.trans (h σ)
  unfold Model.constantTerm initial diagonal
  rw [if_congr hi rfl rfl, sum_levels]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [blockCoefficient,mul_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  have hm := mode_eq_iff χ M ψ he k u
  by_cases hv : M.modeAt k u = ψ
  · rw [ite_eq_left hv,matchWeight,ite_eq_left (hm.mp hv)]
  · rw [ite_eq_right hv,matchWeight,ite_eq_right (mt hm.mpr hv),mul_zero,mul_zero,zero_mul]

include hx he in
theorem error (hi : M.power.range.index ≤ D) (hD : 0 < D) (u : (ZMod n)ˣ) :
    ‖coeff (M.eval u) ψ - asymptoticConstant x χ‖ ≤
      (D:ℝ) * Real.sqrt n / n.totient * (1 + ∑' k, cost k) := by
  let E := (D:ℝ) * Real.sqrt n / n.totient
  have hmain := M.coeff_error_le hx hi u ψ
  have htail : ‖∑' j, diagonal x χ (j+(n+1))‖ ≤ E * ∑' j, cost (j+(n+1)) := by
    refine tsum_of_norm_bounded (((summable_nat_add_iff (n+1)).mpr cost_summable).hasSum.mul_left E)
      fun j => diagonal_bound χ hx _ fun _ => ?_
    have hp : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
    have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
    have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    unfold E
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hd (Real.one_le_sqrt.mpr hn)))
    exact_mod_cast (Nat.totient_le n).trans (by omega : n ≤ j + (n+1))
  have heq : ∑ k ∈ range (n+1), cost k = ∑ k : Levels n,
      3 * d k.val * k.val * 4^(k.val-1) := sum_levels _ _
  rw [asymptoticConstant,← (summable_diagonal χ hx).sum_add_tsum_nat_add (n+1),← add_assoc,
    ← constantTerm_eq χ M ψ he,← cost_summable.sum_add_tsum_nat_add (n+1),heq,
    ← add_assoc, mul_add, ← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add hmain htail)

end TorsionFields.Fourier
