-- Adapted for Lean 4.35.0-rc2 from AxiomMath/erh-totally-real c578e9b.
import Lib.General.Geometry.SerreTheorem
import Mathlib.AlgebraicGeometry.FunctionField

/-! # An effective projective twist of a line

On an integral projective variety, clear the denominators of a rational
trivialization in a finite chart cover. Homogenizing the resulting regular
functions in a projective chart supplies a single nonzero global section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.ThetaTori New.LineBundle
  New.PointFn MvPolynomial Submodule Set

namespace New.Variety

variable {k : Type} [Field k] {A : Over (Spec (CommRingCat.of k))}
  [IsIntegral A.left] {I J : Type} {H : LineBundle A.left J} [Finite J]

local notation "η" => genericPoint A.left
local notation "F" => A.left.functionField
local notation "g" => A.left.fromSpecStalk (genericPoint A.left)

/-- Regular readings on an integral scheme are determined by their generic value. -/
theorem eq_of_agree_at_generic {X : Scheme.{0}} [IsIntegral X]
    {U : X.Opens} {f h : PointFn X} (rf : f.IsRegularOn U) (rh : h.IsRegularOn U)
    (agree : LandsIn (X.fromSpecStalk (genericPoint X)) U →
      f _ (X.fromSpecStalk (genericPoint X)) = h _ (X.fromSpecStalk (genericPoint X)))
    {B : CommRingCat} {t : Spec B ⟶ X} (ht : LandsIn t U) : f B t = h B t := by
  obtain ⟨a, ha⟩ := rf.exists_ofSection
  obtain ⟨b, hb⟩ := rh.exists_ofSection
  suffices a = b by rw [← ha _ _ ht, this, hb _ _ ht]
  by_cases hn : Nonempty U
  · have mem : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hn)
    apply germ_injective_of_isIntegral X _ mem
    rw [← ofSection_fromSpecStalk mem, ← ofSection_fromSpecStalk mem, ha, hb, agree] <;>
      exact landsIn_fromSpecStalk mem
  · have empty : U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      ext x
      exact iff_false_intro fun hx ↦ hn ⟨⟨x,hx⟩⟩
    subst U
    exact Subsingleton.elim ..

/-- On a projective variety every finite family of rational functions has a
common nonzero multiplier making it a family of global homogeneous forms of
one positive degree, in the same chart at the generic point. -/
private theorem homogenize_generic_family (emb : H.IsProjEmbedding A.hom) {ι : Type} [Finite ι]
    (r : ι → F) (j : J) (hj : LandsIn g (H.opens j)) :
    ∃ (d : ℕ) (_ : 0 < d) (b : F), b ≠ 0 ∧ ∃ s : ι → (H.pow d).H0 k,
      ∀ i, (s i).val (fun _ ↦ j) F g = b * r i := by
  classical
  let := Fintype.ofFinite ι
  have mem : η ∈ H.opens j := by
    simpa [landsIn_iff_mem] using hj
  let : Nonempty (H.opens j) := ⟨⟨η,mem⟩⟩
  obtain ⟨aff, φ, onto, _, eval⟩ := emb.exists_affine_chart j
  let := functionField_isFractionRing_of_isAffineOpen A.left _ aff
  let S := Γ(A.left, H.opens j)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) r
  choose w hw using hb
  choose P hP using fun i ↦ onto (w i)
  let d := 1 + Finset.univ.sup fun i ↦ (P i).totalDegree
  let : Algebra k F := (Spec.preimage (g ≫ A.hom)).hom.toAlgebra
  let x (l : J) := H.transition j l F g
  have inForms (i : ι) : algebraMap S F b * r i ∈ formSpan k x d := by
    obtain ⟨Q, hQ, eqn⟩ := exists_homogenization (N := d) (isHomogeneous_X k j) (P i)
      (le_trans (Finset.le_sup (f := fun i ↦ (P i).totalDegree) (Finset.mem_univ i)) (by dsimp [d]; omega))
    refine (map_homogeneousSubmodule_eq_formSpan k x d).le ⟨Q, hQ, ?_⟩
    change aeval x Q = _
    rw [eqn (aeval x) (by simp [x, H.transition_self _ _ _ hj])]
    change eval₂Hom (Spec.preimage (g ≫ A.hom)).hom x (P i) = _
    rw [← eval hj (P i), hP, ofSection_fromSpecStalk mem]
    exact hw i
  let ev : (H.pow d).H0 k →ₗ[k] F :=
    { toFun s := s.val (fun _ ↦ j) F g, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have incl : formSpan k x d ≤ ev.range := by
    apply (span_pow ..).le.trans
    apply span_le.mpr
    rintro y hy
    obtain ⟨v, hv, rfl⟩ := mem_pow_iff_prod.1 hy
    choose c hc using hv
    refine ⟨coordSection (IsLinearSystem.pi fun _ : Fin d ↦ emb.isLinearSystem) c, ?_⟩
    have hm : ev (coordSection (IsLinearSystem.pi fun _ : Fin d ↦ emb.isLinearSystem) c) = ∏ a, x (c a) :=
      pow_transition_apply _ _ c g
    simpa only [hc] using hm
  choose s hs using fun i ↦ incl (inForms i)
  exact ⟨d, by dsimp [d]; omega, algebraMap S F b, (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.prop), s, hs⟩

private theorem exists_nonzero_H0_of_generic {D : LineBundle A.left I}
    (v : I → PointFn A.left) (reg : ∀ a, (v a).IsRegularOn (D.opens a))
    {i : I} (hi : LandsIn g (D.opens i)) {b : F} (hb : b ≠ 0)
    (hv : ∀ a, LandsIn g (D.opens a) → v a F g = D.transition a i F g * b) :
    ∃ s : D.H0 k, s ≠ 0 := by
  choose w hw using fun a ↦ (reg a).exists_ofSection
  let sec (a : I) := ofSection (w a)
  have val (a : I) (ha : LandsIn g (D.opens a)) :
      sec a F g = D.transition a i F g * b := (hw a F g ha).trans (hv a ha)
  have compat (a c : I) (ha : LandsIn g (D.opens a)) (hc : LandsIn g (D.opens c)) :
      sec a F g = D.transition a c F g * sec c F g := by
    rw [val a ha, val c hc, ← mul_assoc, D.transition_trans a c i F g ha hc hi]
  have hreg (a) : (sec a).IsRegularOn (D.opens a) := isRegularOn_ofSection _
  have section' : D.IsSection sec := by
    refine ⟨hreg, fun a c B p ha hc ↦ ?_⟩
    apply eq_of_agree_at_generic ((hreg a).mono (inf_le_left (b := D.opens c)))
      (((D.regular a c).mul (hreg c)).mono (le_inf le_rfl inf_le_right))
      (fun hg ↦ compat a c (landsIn_inf.mp hg).1 (landsIn_inf.mp hg).2) (landsIn_inf.mpr ⟨ha,hc⟩)
  refine ⟨⟨sec, section', fun _ _ _ h ↦ ofSection_eq_zero h _⟩, fun hs ↦ ?_⟩
  have at_i := congrArg (fun s : D.H0 k ↦ s.val i F g) hs
  change sec i F g = 0 at at_i
  rw [val i hi, D.transition_self i F g hi, one_mul] at at_i
  exact hb at_i

/-- Twisting any line on an integral projective scheme over a field by a
positive power of the projective embedding gives a line with a nonzero
global section. The construction works for an arbitrary trivializing cover. -/
theorem exists_effective_projective_twist (emb : H.IsProjEmbedding A.hom) (N : LineBundle A.left I) :
    ∃ (m : ℕ) (_ : 0 < m) (K : Type) (D : LineBundle A.left K),
      D.picClass = N.picClass + m • H.picClass ∧ ∃ s : D.H0 k, s ≠ 0 := by
  classical
  let : IsProper A.hom := emb.isProper
  let : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨T, hT⟩ := N.isOpenCover.exists_finite_of_compactSpace
  let M : LineBundle A.left T :=
    { opens i := N.opens i.val
      transition i j := N.transition i.val j.val
      cover := hT
      regular i j := N.regular i.val j.val
      transition_self i := N.transition_self i.val
      transition_trans i j l := N.transition_trans i.val j.val l.val }
  have hM : N.picClass = M.picClass := LineBundle.picClass_eq_of_le Subtype.val
    (fun _ ↦ le_rfl) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨i₀, hi₀⟩ := M.exists_landsIn g
  obtain ⟨j₀, hj₀⟩ := H.exists_landsIn g
  let r (i : T) := M.transition i i₀ F g
  obtain ⟨m, hm, b, hb, t, ht⟩ := homogenize_generic_family emb r j₀ hj₀
  let P := H.pow m
  let D := M.mul P
  let j : Fin m → J := fun _ ↦ j₀
  have hj : LandsIn g (P.opens j) := (landsIn_iInf g).2 fun _ ↦ hj₀
  refine ⟨m, hm, _, D, LineBundle.picClass_mul.trans
    (congrArg₂ (· + ·) hM.symm (LineBundle.picClass_pow m)), ?_⟩
  refine exists_nonzero_H0_of_generic (D := D) (fun a ↦ (t a.1).val a.2)
    (fun a ↦ ((t a.1).prop.1.1 a.2).mono inf_le_right)
    (i := (i₀, j)) (landsIn_inf.mpr ⟨hi₀, hj⟩) hb ?_
  intro a ha
  rw [(t a.1).prop.1.2 a.2 j F g (landsIn_inf.mp ha).2 hj, ht]
  change P.transition a.2 j F g * (b * r a.1) = r a.1 * P.transition a.2 j F g * b
  rw [← mul_assoc, mul_comm _ (r a.1), mul_assoc]

end New.Variety
