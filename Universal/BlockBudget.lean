import Universal.Budget
import Universal.GridAssembly

/-! Combining the archimedean error, the single sign shift and the single
rounding loss, without multiplying the latter two terms by the number of columns. -/

noncomputable section
namespace TorsionFields.Budget
open Module Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {A : Data x} {r T J a : ℕ} (p : Packet x r T)

omit [Algebra K ℂ] in
theorem eta_nonneg (A : Data x) (r T J : ℕ) : 0 ≤ A.eta r T J := by
  unfold Data.eta; positivity

omit [Algebra K ℂ] in
theorem shift_nonneg (A : Data x) (J : ℕ) : 0 ≤ A.shift J := by
  have := A.rho
  unfold Data.shift; positivity

omit [Algebra K ℂ] in
private lemma sum_budget {m : ℕ} [NeZero m] (hm : m ≤ r) (h : Fits A r T J)
    (Q : Fin m → Polynomial ℤ)
    (hb : ∀ j, (∑ i : Fin (J+1), (((Q j).coeff i.val).natAbs:ℝ)) ≤
      (8:ℝ)^J * (A.Cx * (2*(r:ℝ)*A.eta r T J + if j.val = 0 then A.shift J else 0)) +
        (if j.val = 0 then ((J:ℝ)+1) * A.fmass else 0)) :
    100 * J^3 * (∑ i : Fin (J+1), ∑ j : Fin m, ((Q j).coeff i.val).natAbs) ≤ 8^J := by
  have hr := (NeZero.pos m).trans_le hm
  have hj : 0 < (J:ℝ) := by exact_mod_cast hr.trans_le h.order
  have hC : (m:ℝ) * A.Cx ≤ A.Cstar r := by
    norm_cast
    refine le_trans (b := A.Cx * r) ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_comm]; gcongr
  have hC' : (A.Cx:ℝ) ≤ 2 * A.Cstar r := by
    have hl := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) A.Cx)
      (show (1:ℝ) ≤ m by exact_mod_cast NeZero.pos m)
    linarith
  have he := eta_nonneg A r T J
  have hs := shift_nonneg A J
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [sum_comm,mul_comm,← le_div_iff₀ (by positivity : 0 < 100 * (J:ℝ)^3)]
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fin.val_eq_zero_iff, sum_ite_eq', ite_eq_left (mem_univ _)]
  calc
    _ = (8:ℝ)^J * ((m:ℝ)*A.Cx*(2*r*A.eta r T J) + A.Cx*A.shift J +
        ((J:ℝ)+1)*A.fmass/8^J) := by field_simp
    _ ≤ (8:ℝ)^J * ((A.Cstar r:ℝ)*(2*r*A.eta r T J) + 2*A.Cstar r*A.shift J +
        ((J:ℝ)+1)*A.fmass/8^J) := by gcongr
    _ ≤ _ := by
      rw [show (A.Cstar r:ℝ)*(2*r*A.eta r T J) = 2*r*A.Cstar r*A.eta r T J by ring,
        div_eq_mul_one_div ((8:ℝ)^J) (_ * _)]
      exact mul_le_mul_of_nonneg_left h.error (by positivity)

/-- The non-normalized input has an extra m, canceled exactly before reading
its character. All powers of 8 are absorbed into the integer array. -/
theorem letter_of_coords (hx : ‖algebraMap K ℂ x‖ < 1) (h : Fits A r T J)
    {V : Polynomial K} {y : Fin p.m → K} (hy : Coords A p J a V y)
    (hq : ∀ i, ShortPoly A r T J (y i) (i.val = 0)) :
    ∃ b : Letter J, ∀ σ : Gal(ℂ/K),
      phaseOf p.root σ.toRingEquiv = b.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ b.2.val := by
  choose Q hd he hb using hq
  let P : Block J := ⟨p.m,p.lo,p.hi.trans h.order,fun i j => (Q j).coeff i.val,
    sum_budget p.hi h Q (by
      intro j
      by_cases hj : j.val = 0 <;> simpa [hj] using hb j)⟩
  let X := algebraMap K ℂ x
  have eq (z : ℂ) (hz : z^p.m = 1) :
      1 + P.eval X z = (((a*p.m : ℕ):ℂ)^p.m / p.m) * p.U.eval₂ (algebraMap K ℂ) z *
        (V.eval₂ (algebraMap K ℂ) z)^p.m := by
    rw [← hy.2.1 _ _ hz]
    apply congrArg (1 + ·)
    change ((∑ i : Fin (J+1), ∑ j : Fin p.m, ((Q j).coeff i.val : ℂ) * X^i.val * z^j.val) /
      (8:ℂ)^J) = _
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul,eval_coded (Q j) (hd j) (algebraMap K ℂ) x,he,map_mul,map_pow,map_ofNat,
      mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero J (by norm_num : (8:ℂ) ≠ 0))]
  let t (u : (ZMod p.m)ˣ) := ((a*p.m:ℕ):ℂ) *
    V.eval₂ (algebraMap K ℂ) (principal p.m ^ u.val.val)
  have heq (v : (ZMod p.m)ˣ) : P.root X 1 v ^ p.m = p.root v ^ p.m * t v ^ p.m := by
    have he := eq _ (prim_power v)
    rw [p.power] at he
    have hh : P.root X 1 v ^ p.m = 1 + P.eval X (principal p.m ^ v.val.val) := P.root_pow hx v
    rw [hh,he]
    have hp : (p.m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    unfold t
    field_simp
    ring
  have hn (v : (ZMod p.m)ˣ) : p.root v ≠ 0 ∧ t v ≠ 0 := by
    have hh := heq v
    have hy : p.root v ^ p.m * t v ^ p.m ≠ 0 := hh ▸ pow_ne_zero p.m (P.root_ne_zero X 1 v)
    exact ⟨fun h0 => hy (by rw [h0,zero_pow (NeZero.ne p.m),zero_mul]),
      fun h0 => hy (by rw [h0,zero_pow (NeZero.ne p.m),mul_zero])⟩
  refine ⟨⟨P,1⟩,fun σ => ?_⟩
  change _ = P.phase X _ ^ (1 : ZMod p.m).val
  rw [(ZMod.val_eq_one p.lo 1).mpr rfl,pow_one]
  refine (phaseOf_change_mul (fun v => (hn v).1) (fun v => (hn v).2) heq σ.toRingEquiv ?_).symm
  intro v
  change σ (t v) = _
  unfold t
  rw [map_mul,map_natCast,eval_cyc V σ v]

end TorsionFields.Budget
