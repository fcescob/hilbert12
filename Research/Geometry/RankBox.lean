import Research.Geometry.RankShift
import Research.Geometry.RankEliminate

namespace TorsionFields.Geometry.RankTest
open MvPolynomial Filter

variable {D : Type*} [Field D] {n r s u : ℕ}

/-- The extra `s` in each direction accommodates every translate used in one step. -/
private theorem eval_box_add {x : Fin r → Fin (n+1) → D}
    {P : MvPolynomial (Fin (n+1)) D}
    (hv : ∀ v : Box r (width (n+1) s), eval (boxPoint x v) P = 0)
    (v : Box r (s+1)) (w : Box r (width n s)) :
    eval (fun j => boxPoint x v j * boxPoint x w j) P = 0 := by
  let t : Box r (width (n+1) s) := fun i => ⟨(v i).val + (w i).val, by
    have hv' := (v i).isLt
    have hw := (w i).isLt
    unfold width at hw ⊢
    rw [Nat.succ_mul]
    omega⟩
  have ht : boxPoint x t = fun j => boxPoint x v j * boxPoint x w j := by
    funext j
    simp only [t, boxPoint, word, pow_add, Finset.prod_mul_distrib]
  rw [← ht]
  exact hv t

/-- Replacing `s^u` by `2 * (s^u)^2` costs at most one more power than doubling
`u`. The quantity `(u + 1) * 2^(n + 2)` stays fixed as a variable is eliminated. -/
private theorem step_bounds (hs : 2 ≤ s) (hr : (u+1) * 2^(n+1+2) ≤ r) :
    (s^u)^2 < (s+1)^r ∧ 2 * (s^u)^2 ≤ s^(u*2+1) ∧ (u*2+1+1) * 2^(n+2) ≤ r := by
  have hnext : (u*2+1+1) * 2^(n+2) ≤ r := by
    rw [show u*2+1+1 = (u+1)*2 by omega, Nat.mul_assoc, ← pow_succ']
    exact hr
  have hru : u*2+1+1 ≤ r :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans hnext
  refine ⟨?_, ?_, hnext⟩
  · rw [← pow_mul]
    exact (Nat.pow_lt_pow_right hs (by omega : u*2 < r)).trans_le
      (Nat.pow_le_pow_left (Nat.le_succ s) r)
  · rw [pow_succ' s (u*2), pow_mul]
    exact Nat.mul_le_mul_right _ hs

private theorem Independent.eliminate_box {x : Fin r → Fin (n+1) → D}
    (h : Independent x) {L : ℕ} (hL : L^2 < (s+1)^r)
    {P : MvPolynomial (Fin (n+1)) D} (hP : P ≠ 0) (hd : P.totalDegree ≤ L)
    (hv : ∀ v : Box r (width (n+1) s), eval (boxPoint x v) P = 0) :
    ∃ F : MvPolynomial (Fin n) D, F ≠ 0 ∧ F.totalDegree ≤ 2 * L^2 ∧
      ∀ w : Box r (width n s), eval (boxPoint (fun i j => x i j.succ) w) F = 0 := by
  obtain ⟨Q, hQ, hQP, hX, hvan⟩ := h.strip hP hv
  have hQL := hQP.trans hd
  obtain ⟨v, hcop⟩ := h.exists_shift hQ hX ((Nat.pow_le_pow_left hQL 2).trans_lt hL)
  obtain ⟨F, hF, hdeg, hzero⟩ := eliminate hQ (translate_ne_zero hQ (h.boxPoint_ne_zero v))
    hcop hQL ((totalDegree_translate_le Q (boxPoint x v)).trans hQL)
  refine ⟨F, hF, hdeg, fun w => hzero (boxPoint x w) ?_ ?_⟩
  · simpa [boxPoint, word] using! eval_box_add hvan (fun _ => ⟨0, Nat.succ_pos s⟩) w
  · rw [eval_translate]
    exact eval_box_add hvan v w

private theorem Independent.no_zero_box_aux {x : Fin r → Fin n → D}
    (h : Independent x) (hs : 2 ≤ s) (hr : (u+1) * 2^(n+2) ≤ r)
    (P : MvPolynomial (Fin n) D) (hd : P.totalDegree ≤ s^u)
    (hv : ∀ v : Box r (width n s), eval (boxPoint x v) P = 0) : P = 0 := by
  induction n generalizing u with
  | zero =>
    obtain ⟨a, rfl⟩ := C_surjective (Fin 0) P
    have ha := hv (fun _ => ⟨0, Nat.succ_pos _⟩)
    rw [eval_C] at ha
    rw [ha, map_zero]
  | succ n ih =>
    by_contra hP
    obtain ⟨hsize, hgrowth, hr'⟩ := step_bounds hs hr
    obtain ⟨F, hF, hdeg, hvan⟩ := h.eliminate_box hsize hP hd hv
    have hproj : Independent (fun i (j : Fin n) => x i j.succ) := by
      simpa only [Fin.succAbove_zero] using h.project 0
    exact hF (ih hproj hr' F (hdeg.trans hgrowth) hvan)

/-- For sufficiently large boxes, evaluation detects every nonzero polynomial of
bounded total degree on a jointly multiplicatively independent array. -/
theorem Independent.no_zero_box {x : Fin (tests n) → Fin n → D} (h : Independent x) :
    ∀ᶠ s in atTop, ∀ P : MvPolynomial (Fin n) D, P.totalDegree ≤ n * degree n s →
      (∀ v : Box (tests n) (width n s), eval (boxPoint x v) P = 0) → P = 0 := by
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 2] with s hns hs P hd hv
  refine h.no_zero_box_aux (u := 2*n+1) hs le_rfl P (hd.trans ?_) hv
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hns

#print axioms Independent.no_zero_box

end TorsionFields.Geometry.RankTest
