import Research.Geometry.FixedLift

/-! Simultaneous pullback of a Frobenius lift and a Frobenius automorphism
of the coefficient ring. The one-step endomorphism need not be over the
new base, but its period iterate is the ordinary base change. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison

namespace Reduces
variable {R O : Type} [CommRing R] [CommRing O] {X : Scheme.{0}}
  {π : X ⟶ Spec (.of R)} {f : X ⟶ X} {p : ℕ}
  (h : Reduces π f (p : R) p) (i : R →+* O) (σ : O ≃+* O) (hi : σ.toRingHom.comp i = i)
local notation "S" => pullback π (sp i)
local notation "pr₁" => pullback.fst π (sp i)
local notation "pr₂" => pullback.snd π (sp i)

/-- The arithmetic lift acts also on the second factor. -/
def twist : S ⟶ S :=
  pullback.lift (pr₁ ≫ f) (pr₂ ≫ sp σ.toRingHom) (by
    rw [Category.assoc, h.over, pullback.condition, Category.assoc, ← sp_comp, hi])

@[reassoc]
lemma twist_fst : h.twist i σ hi ≫ pr₁ = pr₁ ≫ f := pullback.lift_fst ..

@[reassoc]
lemma twist_snd : h.twist i σ hi ≫ pr₂ = pr₂ ≫ sp σ.toRingHom := pullback.lift_snd ..

lemma twist_pow_fst (n : ℕ) :
    (End.of (h.twist i σ hi) ^ n) ≫ pr₁ = pr₁ ≫ End.of f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, End.one_def, End.one_def, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, Category.assoc, h.twist_fst,
      ← Category.assoc, ih, Category.assoc]

lemma twist_pow_snd (n : ℕ) :
    (End.of (h.twist i σ hi) ^ n) ≫ pr₂ = pr₂ ≫ sp (σ.toRingHom ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, End.one_def, Category.id_comp, RingHom.one_def,
      show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', End.mul_def, Category.assoc, h.twist_snd, ← Category.assoc, ih,
      Category.assoc, ← sp_comp, pow_succ, RingHom.mul_def]

variable {a : ℕ}

lemma twist_pow_over (hper : σ.toRingHom ^ a = 1) :
    (End.of (h.twist i σ hi) ^ a) ≫ pr₂ = pr₂ := by
  rw [h.twist_pow_snd, hper, RingHom.one_def,
    show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _, Category.comp_id]

/-- Identify the power with any presentation of the base change of `f^a`. -/
theorem twist_pow_eq (hper : σ.toRingHom ^ a = 1) {g : S ⟶ S}
    (h₁ : g ≫ pr₁ = pr₁ ≫ End.of f ^ a) (h₂ : g ≫ pr₂ = pr₂) :
    (show S ⟶ S from End.of (h.twist i σ hi) ^ a) = g := by
  apply pullback.hom_ext
  · exact (h.twist_pow_fst i σ hi a).trans h₁.symm
  · exact (h.twist_pow_over i σ hi hper).trans h₂.symm

variable [IsLocalRing O] (hp : maximalIdeal O = Ideal.span {(p : O)})
  (hσ : ∀ b, residue O (σ b) = residue O b ^ p)
include hp hσ

/-- Absolute Frobenius on the whole special fiber, including nilpotents. -/
theorem twist_affine {A : Type} [CommRing A] (j : O →+* A) (hj : j (p : O) = 0)
    (P : Spec (.of A) ⟶ S) (hP : P ≫ pr₂ = sp j) :
    ∃ F : A →+* A, (∀ b, F b = b ^ p) ∧ P ≫ h.twist i σ hi = sp F ≫ P := by
  obtain ⟨F, hF, he⟩ := h.affine A (j.comp i) (by rw [RingHom.comp_apply, map_natCast, hj])
    (P ≫ pr₁) (by rw [Category.assoc, pullback.condition, ← Category.assoc, hP, sp_comp])
  have hm : maximalIdeal O ≤ RingHom.ker j := by
    rw [hp, Ideal.span_singleton_le_iff_mem]; exact hj
  have hFi : F.comp j = j.comp σ.toRingHom := by
    apply RingHom.ext
    intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, hF, ← map_pow, ← sub_eq_zero, ← map_sub]
    apply hm
    rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
    exact (hσ b).symm
  refine ⟨F, hF, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h.twist_fst, ← Category.assoc, he, Category.assoc]
  · rw [Category.assoc, h.twist_snd, ← Category.assoc, hP, Category.assoc, hP,
      ← sp_comp, ← sp_comp, hFi]

/-- In particular the arithmetic lift fixes every point above the closed point. -/
lemma twist_fixed {y : ↥S} (hy : pr₂ y = closedPoint O) : h.twist i σ hi y = y := by
  let t : Spec ((S).residueField y) := ⟨⊥, inferInstance⟩
  obtain ⟨j, hj⟩ := Spec.map_surjective ((S).fromSpecResidueField y ≫ pr₂)
  have he : Spec.map j t = closedPoint O := by
    rw [hj, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hy]
  have hjp : j.hom (p : O) = 0 := by
    have hh : (p : O) ∈ (Spec.map j t).asIdeal := by
      rw [he]; change (p : O) ∈ maximalIdeal O; rw [hp]; exact Ideal.mem_span_singleton_self _
    exact hh
  obtain ⟨F, _, hf⟩ := h.twist_affine i σ hi hp hσ j.hom hjp ((S).fromSpecResidueField y) hj.symm
  have e := congrArg (fun m : Spec ((S).residueField y) ⟶ S => m t) hf
  rwa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at e

/-- The first untwisted iterate satisfies the ordinary relative reduction test. -/
theorem twist_pow_reduces (hper : σ.toRingHom ^ a = 1) :
    Reduces pr₂ (End.of (h.twist i σ hi) ^ a) (p : O) (p ^ a) where
  «over» := h.twist_pow_over i σ hi hper
  affine A _ j hj P hP := by
    obtain ⟨F, hF, he⟩ := h.twist_affine i σ hi hp hσ j hj P hP
    suffices ∀ n : ℕ, ∃ G : A →+* A, (∀ b, G b = b ^ (p ^ n)) ∧
        P ≫ End.of (h.twist i σ hi) ^ n = sp G ≫ P from this a
    intro n
    induction n with
    | zero =>
      refine ⟨RingHom.id _, fun _ => by simp, ?_⟩
      rw [pow_zero, End.one_def, Category.comp_id,
        show sp (RingHom.id A) = 𝟙 _ from Spec.map_id _, Category.id_comp]
    | succ n ih =>
      obtain ⟨G, hG, e⟩ := ih
      refine ⟨G.comp F, fun b => ?_, ?_⟩
      · rw [RingHom.comp_apply, hF, map_pow, hG, pow_succ, pow_mul]
      · rw [pow_succ', End.mul_def, ← Category.assoc, e, Category.assoc, he, sp_comp,
          Category.assoc]

end Reduces
#print axioms Reduces.twist_pow_eq
#print axioms Reduces.twist_affine
#print axioms Reduces.twist_fixed
#print axioms Reduces.twist_pow_reduces
end TorsionFields.Geometry.Disk
