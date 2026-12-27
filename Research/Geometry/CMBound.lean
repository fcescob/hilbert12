import Research.Geometry.CMEffective
import Lib.General.Geometry.EffectiveProjectiveTwist

/-! Effective differences of line bundles and quadratic estimates for sums of morphisms. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New

variable {k : Type} [Field k] {A B : Over (Spec (.of k))} {ι κ : Type}
  {L : LineBundle A.left ι} {N : LineBundle A.left κ} {b c d e : Pic A.left}

/-- Isomorphic bundles have nonzero sections simultaneously. Transport is the lift of the
identity map, hence injective even without an integrality hypothesis. -/
lemma exists_ne_zero_iff_of_isIsomorphic (h : L.IsIsomorphic N) :
    (∃ s : L.H0 k, s ≠ 0) ↔ ∃ t : N.H0 k, t ≠ 0 := by
  have transfer {I J : Type} {P : LineBundle A.left I} {Q : LineBundle A.left J}
      (he : P.IsIsomorphic Q) (s : P.H0 k) (hs : s ≠ 0) : ∃ t : Q.H0 k, t ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Variety.exists_isSectionLift (L := P) (N := Q) (𝟙 A)
      (by simpa using LineBundle.picClass_eq_iff.mpr he.symm)
    exact ⟨φ s, fun hz ↦ hs (hφ.injective (hz.trans (map_zero φ).symm))⟩
  exact ⟨fun ⟨s, hs⟩ ↦ transfer h s hs, fun ⟨t, ht⟩ ↦ transfer h.symm t ht⟩

lemma Effective.of_picClass (hc : Effective (A := A) c) (hL : L.picClass = c) :
    ∃ s : L.H0 k, s ≠ 0 := by
  obtain ⟨_, M, hM, s, hs⟩ := hc
  exact (exists_ne_zero_iff_of_isIsomorphic
    (LineBundle.picClass_eq_iff.mp (hM.trans hL.symm))).mp ⟨s, hs⟩

lemma effective_picClass_iff : Effective (A := A) L.picClass ↔ ∃ s : L.H0 k, s ≠ 0 :=
  ⟨fun h ↦ h.of_picClass rfl, fun hs ↦ ⟨ι, L, rfl, hs⟩⟩

/-- Multiply sections in the joint trivializations. Both factors are already zero off
of their respective charts. -/
def tensorSection (s : L.H0 k) (t : N.H0 k) : (L.mul N).H0 k := by
  refine ⟨fun a ↦ s.val a.1 * t.val a.2, ⟨fun a ↦ (s.prop.1.1 a.1).mul (t.prop.1.1 a.2),
    fun a b R p ha hb ↦ ?_⟩, fun a R p ha ↦ ?_⟩
  · obtain ⟨ha₁, ha₂⟩ := LineBundle.landsIn_mul_opens_iff.mp ha
    obtain ⟨hb₁, hb₂⟩ := LineBundle.landsIn_mul_opens_iff.mp hb
    simp only [Pi.mul_apply, s.prop.1.2 _ _ R p ha₁ hb₁, t.prop.1.2 _ _ R p ha₂ hb₂,
      LineBundle.mul_transition]
    exact mul_mul_mul_comm ..
  · obtain h | h := not_and_or.mp (LineBundle.landsIn_mul_opens_iff.not.mp ha)
    · simp [s.prop.2 _ R p h]
    · simp [t.prop.2 _ R p h]

section Integral
variable [AlgebraicGeometry.IsIntegral A.left]
local notation "g" => A.left.fromSpecStalk (genericPoint A.left)

/-- A nonzero global section is nonzero at the generic point in every chart containing it. -/
lemma section_ne_zero_at_generic {s : L.H0 k} (hs : s ≠ 0) {i : ι}
    (hi : LandsIn g (L.opens i)) : s.val i A.left.functionField g ≠ 0 := by
  intro hzero
  apply hs
  refine Variety.H0_ext fun {j} hj hz _ _ hp ↦
    Variety.eq_of_agree_at_generic hj hz (fun hj' ↦ ?_) hp
  rw [s.prop.1.2 j i _ _ hj' hi, hzero, mul_zero]
  rfl

lemma tensorSection_ne_zero {s : L.H0 k} {t : N.H0 k} (hs : s ≠ 0) (ht : t ≠ 0) :
    tensorSection s t ≠ 0 := by
  obtain ⟨i, hi⟩ := L.exists_landsIn g
  obtain ⟨j, hj⟩ := N.exists_landsIn g
  intro h
  exact mul_ne_zero (section_ne_zero_at_generic hs hi) (section_ne_zero_at_generic ht hj)
    (congrArg (fun r : (L.mul N).H0 k ↦ r.val (i, j) A.left.functionField g) h)

lemma Effective.add (hb : Effective (A := A) b) (hc : Effective (A := A) c) :
    Effective (A := A) (b + c) := by
  obtain ⟨_, P, rfl, s, hs⟩ := hb
  obtain ⟨_, Q, rfl, t, ht⟩ := hc
  exact ⟨_, P.mul Q, LineBundle.picClass_mul, tensorSection s t, tensorSection_ne_zero hs ht⟩

end Integral

section Nonempty
variable [Nonempty A.left]

lemma Effective.zero : Effective (A := A) 0 := by
  let P : LineBundle A.left Unit := LineBundle.one
  let s : P.H0 k := ⟨1, by
    simp [P, LineBundle.mem_H0, LineBundle.IsSection, PointFn.IsRegularOn]⟩
  obtain ⟨x⟩ := ‹Nonempty A.left›
  refine ⟨_, P, LineBundle.picClass_one, s, fun h ↦ ?_⟩
  exact one_ne_zero (α := A.left.presheaf.stalk x)
    (congrArg (fun t : P.H0 k ↦ t.val () _ (A.left.fromSpecStalk x)) h)

lemma Effective.of_isLinearSystem (hL : L.IsLinearSystem) : Effective (A := A) L.picClass := by
  obtain ⟨x⟩ := ‹Nonempty A.left›
  obtain ⟨i, hi⟩ := L.exists_landsIn (A.left.fromSpecStalk x)
  refine ⟨ι, L, rfl, Variety.coordSection hL i, fun h ↦ ?_⟩
  exact one_ne_zero ((L.transition_self i _ _ hi).symm.trans
    (congrArg (fun t : L.H0 k ↦ t.val i _ (A.left.fromSpecStalk x)) h))

lemma Effective.pull_linearSystem {P : LineBundle B.left ι} (hP : P.IsLinearSystem)
    (f : A ⟶ B) : Effective (A := A) (P.picClass.pull f.left) :=
  Effective.of_isLinearSystem (hP.pull f.left)

lemma Effective.pull_projEmbedding {P : LineBundle B.left ι} (hP : P.IsProjEmbedding B.hom)
    (f : A ⟶ B) : Effective (A := A) (P.picClass.pull f.left) :=
  Effective.pull_linearSystem hP.isLinearSystem f

lemma Bounded.refl (c : Pic A.left) : Bounded (A := A) c c := by
  rw [Bounded, sub_self]
  exact Effective.zero

end Nonempty

section Comparison
variable [AlgebraicGeometry.IsIntegral A.left]

lemma Effective.nsmul (hc : Effective (A := A) c) (n : ℕ) : Effective (A := A) (n • c) := by
  induction n with
  | zero => rw [zero_smul]; exact Effective.zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hc

lemma Effective.sum {I : Type*} (s : Finset I) (C : I → Pic A.left)
    (hC : ∀ i ∈ s, Effective (A := A) (C i)) : Effective (A := A) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Effective.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hC i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ hC j (Finset.mem_insert_of_mem hj))

lemma Bounded.trans (hbc : Bounded (A := A) b c) (hcd : Bounded (A := A) c d) :
    Bounded (A := A) b d := by
  unfold Bounded at *
  rw [← sub_add_sub_cancel d c b]
  exact hcd.add hbc

lemma Bounded.add (hbc : Bounded (A := A) b c) (hde : Bounded (A := A) d e) :
    Bounded (A := A) (b + d) (c + e) := by
  unfold Bounded at *
  rw [add_sub_add_comm]
  exact hbc.add hde

lemma Bounded.nsmul (hbc : Bounded (A := A) b c) (m : ℕ) :
    Bounded (A := A) (m • b) (m • c) := by
  unfold Bounded at *
  rw [← smul_sub]
  exact hbc.nsmul m

lemma Effective.bounded_nsmul (hc : Effective (A := A) c) {m n : ℕ} (hmn : m ≤ n) :
    Bounded (A := A) (m • c) (n • c) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Bounded, add_nsmul, add_sub_cancel_left]
  exact hc.nsmul q

lemma Bounded.nsmul_mono (hbc : Bounded (A := A) b c) (hc : Effective (A := A) c)
    {m n : ℕ} (hmn : m ≤ n) : Bounded (A := A) (m • b) (n • c) :=
  (hbc.nsmul m).trans (hc.bounded_nsmul hmn)

end Comparison

section Quadratic
variable [AddObj B] {D : Pic B.left}

/-- Over a field the constant term of the parallelogram law vanishes. -/
lemma pull_add_add_pull_sub (hD : D.ParallelogramLaw) (f g : A ⟶ B) :
    D.pull (f + g).left + D.pull (f - g).left = 2 • D.pull f.left + 2 • D.pull g.left := by
  have eq := hD f g
  simp only [Variety.atPoint_zero, smul_zero, add_zero, smul_add] at eq
  exact eq

lemma pull_neg (hD : D.ParallelogramLaw) (f : A ⟶ B) : D.pull (-f).left = D.pull f.left := by
  have eq := hD (0 : A ⟶ B) f
  simp only [zero_add, zero_sub, Variety.atPoint_zero, add_zero, two_smul ℕ] at eq
  exact add_left_cancel eq

lemma pull_nsmul (hD : D.ParallelogramLaw) (f : A ⟶ B) (n : ℕ) :
    D.pull (n • f).left = n ^ 2 • D.pull f.left := by
  simpa only [← Pic.pull_comp, ← Over.comp_left, comp_nsmul, Category.comp_id, map_nsmul] using
    congrArg (Pic.pull f.left) (Variety.pull_nsmul_eq_sq_smul hD n)

lemma pull_zsmul_natAbs (hD : D.ParallelogramLaw) (f : A ⟶ B) (m : ℤ) :
    D.pull (m • f).left = m.natAbs ^ 2 • D.pull f.left := by
  cases m with
  | ofNat n => simpa using pull_nsmul hD f n
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, neg_smul, pull_neg hD, natCast_zsmul, pull_nsmul hD,
      Int.natAbs_neg, Int.natAbs_natCast]

lemma pull_zsmul (hD : D.ParallelogramLaw) (f : A ⟶ B) (m : ℤ) :
    D.pull (m • f).left = m ^ 2 • D.pull f.left := by
  rw [pull_zsmul_natAbs hD, ← natCast_zsmul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

/-- The comparison class formed from the fixed homomorphisms still satisfies the
parallelogram law, so it too scales quadratically under multiplication. -/
lemma parallelogramLaw_sum_pull [AddObj A] (hD : D.ParallelogramLaw)
    {I : Type*} [Fintype I] (f : I → (A ⟶ B)) (hf : ∀ i, IsAdditive (f i)) :
    Pic.ParallelogramLaw (A := A) (∑ i, D.pull (f i).left) := by
  intro T x y
  simp only [Pic.atPoint, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hf i
  simp only [← Pic.pull_comp, ← Over.comp_left, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
  exact hD (x ≫ f i) (y ≫ f i)

end Quadratic

section Bounds
variable [IsAlgClosed k] [IsAbelianScheme A] [IsAbelianScheme B] {P : LineBundle B.left ι}

lemma Bounded.pull_add (hP : P.IsLinearSystem) (hD : P.picClass.ParallelogramLaw)
    (f g : A ⟶ B) : Bounded (A := A) (P.picClass.pull (f + g).left)
      (2 • P.picClass.pull f.left + 2 • P.picClass.pull g.left) := by
  rw [Bounded, ← pull_add_add_pull_sub hD f g, add_sub_cancel_left]
  exact Effective.pull_linearSystem hP (f - g)

lemma Bounded.pull_sub (hP : P.IsLinearSystem) (hD : P.picClass.ParallelogramLaw)
    (f g : A ⟶ B) : Bounded (A := A) (P.picClass.pull (f - g).left)
      (2 • P.picClass.pull f.left + 2 • P.picClass.pull g.left) := by
  rw [Bounded, ← pull_add_add_pull_sub hD f g, add_sub_cancel_right]
  exact Effective.pull_linearSystem hP (f + g)

lemma Bounded.pull_finset_sum_zsmul (hP : P.IsLinearSystem) (hD : P.picClass.ParallelogramLaw)
    {I : Type*} (s : Finset I) (f : I → (A ⟶ B)) (a : I → ℤ) {n : ℕ}
    (ha : ∀ i ∈ s, (a i).natAbs ≤ n) :
    Bounded (A := A) (P.picClass.pull (∑ i ∈ s, a i • f i).left)
      ((2 ^ s.card * n ^ 2) • ∑ i ∈ s, P.picClass.pull (f i).left) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, smul_zero]
    have hz : P.picClass.pull (0 : A ⟶ B).left = 0 := Variety.atPoint_zero
    rw [hz]
    exact Bounded.refl _
  | @insert i s hi ih =>
    have hi' : Bounded (A := A) (P.picClass.pull (a i • f i).left)
        ((2 ^ s.card * n ^ 2) • P.picClass.pull (f i).left) := by
      rw [pull_zsmul_natAbs hD]
      apply (Effective.pull_linearSystem hP (f i)).bounded_nsmul
      exact (Nat.pow_le_pow_left (ha i (Finset.mem_insert_self ..)) 2).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    have hs := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      pow_succ', mul_assoc, ← smul_smul, smul_add (2 ^ s.card * n ^ 2), smul_add]
    exact (Bounded.pull_add hP hD _ _).trans ((hi'.nsmul 2).add (hs.nsmul 2))

lemma Bounded.pull_sum_zsmul (hP : P.IsLinearSystem) (hD : P.picClass.ParallelogramLaw)
    {I : Type*} [Fintype I] (f : I → (A ⟶ B)) (a : I → ℤ) {n : ℕ}
    (ha : ∀ i, |a i| ≤ (n : ℤ)) :
    Bounded (A := A) (P.picClass.pull (∑ i, a i • f i).left)
      ((2 ^ Fintype.card I * n ^ 2) • ∑ i, P.picClass.pull (f i).left) := by
  refine Bounded.pull_finset_sum_zsmul hP hD Finset.univ f a fun i _ ↦ ?_
  exact (Nat.cast_le (α := ℤ)).mp (by simpa only [Int.natCast_natAbs] using ha i)

end Bounds
end TorsionFields.Geometry.CMModel
