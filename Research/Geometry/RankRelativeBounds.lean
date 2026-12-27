import Research.Geometry.RankRigidity
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Normed.Algebra.Ultra

/-! The determinant argument only needs the *base* embeddings to land in
`ℚp`. The point, frame and eigenvalues may have arbitrary local degree. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Filter
open scoped Classical

variable {p r k n L S : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
  [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma norm_p_extension (p : ℕ) [Fact p.Prime] (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F] :
    ‖(p : F)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap',Padic.norm_p]

omit [IsUltrametricDist F] in
private lemma extension_p_ne_zero : (p : F) ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [← norm_pos_iff,norm_p_extension]
  positivity

private lemma norm_minor_word (g : Fin k → Fin n → F)
    (hg : ∀ i j, ‖g i j - 1‖ ≤ (p : ℝ)⁻¹)
    (w : Fin r → Fin k → ℕ) (M : ℕ) (u : Box n L → Box r S) :
    ‖(minor (fun i => word g (w i)) u).det‖ ≤ (p : ℝ)⁻¹ ^ (M * (L^n-M^k)) := by
  let v := NormedField.valuation (K := F)
  let O := v.integer
  let j : O →+* F := O.subtype
  have ho (x : O) : ‖j x‖ ≤ 1 := x.property
  have hp := extension_p_ne_zero (p := p) (F := F)
  have hs (i : Fin k) (t : Fin n) : (g i t - 1) / (p : F) ∈ O := by
    change ‖(g i t - 1) / (p : F)‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr hp),norm_p_extension]
    exact hg i t
  let c (i : Fin k) (t : Fin n) : O := ⟨_,hs i t⟩
  let G (i : Fin k) (t : Fin n) := (p : O) * c i t + 1
  have hG (i t) : j (G i t) = g i t := by
    dsimp only [G]
    rw [map_add,map_mul,map_natCast,map_one]
    change (p : F) * ((g i t - 1) / p) + 1 = g i t
    rw [mul_div_cancel₀ _ hp,sub_add_cancel]
  have H (i t) : (p : O) ∣ G i t - 1 := ⟨c i t,add_sub_cancel_right _ _⟩
  have he : (minor (fun i => word g (w i)) u).det = j (minor (fun i => word G (w i)) u).det := by
    rw [RingHom.map_det]
    congr 1
    ext i t
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,minor_apply,mon,boxPoint,word,
      map_prod,map_pow,hG]
  obtain ⟨a,ha⟩ := pow_dvd_det_words (p : O) G H w M u
  rw [he,ha,map_mul,map_pow,map_natCast,norm_mul,norm_pow,norm_p_extension]
  exact mul_le_of_le_one_right (by positivity) (ho a)

theorem minor_low_extension (g : Fin k → Fin n → F) (hg : ∀ i j, ‖g i j - 1‖ ≤ (p : ℝ)⁻¹)
    (y : Fin r → Fin n → F) (hy : ∀ i, y i ∈ closure (Set.range (word g)))
    (M : ℕ) (u : Box n L → Box r S) :
    ‖(minor y u).det‖ ≤ (p : ℝ)⁻¹ ^ (M * (L^n-M^k)) := by
  have cont : Continuous fun z : Fin r → Fin n → F => ‖(minor z u).det‖ := by
    simp only [Matrix.det_apply',minor_apply,mon,boxPoint,word]
    fun_prop
  have hm : y ∈ closure (Set.univ.pi (fun _ : Fin r => Set.range (word g))) := by
    rw [closure_pi_set]
    exact fun i _ => hy i
  refine closure_minimal ?_ (isClosed_le cont (continuous_const (y :=
    (p : ℝ)⁻¹ ^ (M * (L^n-M^k))))) hm
  intro z hz
  choose w hw using fun i => hz i (Set.mem_univ _)
  exact (funext hw) ▸ norm_minor_word g hg w M u

theorem not_in_rank_extension {D : Type} [Field D] [NumberField D] (ι : D →+* F)
    {x : Fin (tests n) → Fin n → D} (h : Independent x) (hk : k < n)
    (g : Fin k → Fin n → F) (hg : ∀ i j, ‖g i j - 1‖ ≤ (p : ℝ)⁻¹)
    (hx : ∀ i, (fun j => ι (x i j)) ∈ closure (Set.range (word g))) : False := by
  obtain ⟨C,hC⟩ := minor_height (p := p) ι x
  obtain ⟨s,hbox,hs,hlarge⟩ := (h.no_zero_box.and ((eventually_ge_atTop 2).and
    (eventually_gt_atTop (2*C*(n+1))))).exists
  obtain ⟨u,hu⟩ := exists_nonzero_minor x hbox
  have hbound := minor_low_extension g hg (fun i j => ι (x i j)) hx (precision n s) u
  have he : ι (minor x u).det = (minor (fun i j => ι (x i j)) u).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,minor_apply,mon,boxPoint,word,map_prod,map_pow]
  have hd : 0 < degree n s := pow_pos (show 0 < s by omega) _
  have hw : 0 < width n s := Nat.succ_pos _
  exact (order_gap hk hs hlarge).not_ge (hC hd hw u hu _ (he.symm ▸ hbound))

#print axioms minor_low_extension
#print axioms not_in_rank_extension
end TorsionFields.Geometry.RankTest
