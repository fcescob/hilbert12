import Research.Geometry.FiniteMorphism
import Research.Geometry.ReturnComparisonLocal

/-! Absolute Frobenius on the full special fiber after changing the local base. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing PrimeSpectrum
open ReturnComparison

variable {O : Type} [CommRing O] {X Z : Scheme.{0}}

/-- The endomorphism is over the base and acts by absolute `Q`-power Frobenius
on affine tests killed by `p`, including tests with nilpotents. The existence
of the power homomorphism is part of the test, not a precondition. -/
structure Reduces (π : X ⟶ Spec (CommRingCat.of O)) (f : X ⟶ X) (p : O) (Q : ℕ) : Prop where
  «over» : f ≫ π = π
  affine : ∀ (R : Type) [CommRing R] (i : O →+* R), i p = 0 →
    ∀ (P : Spec (CommRingCat.of R) ⟶ X), P ≫ π = sp i →
      ∃ F : R →+* R, (∀ a, F a = a ^ Q) ∧ P ≫ f = sp F ≫ P

namespace Reduces
variable {π : X ⟶ Spec (CommRingCat.of O)} {f g : X ⟶ X} {p : O} {Q N : ℕ}

lemma test (h : Reduces π f p Q) {R : Type} [CommRing R] (i : O →+* R) (hi : i p = 0)
    (F : R →+* R) (hF : ∀ a, F a = a ^ Q) (P : Spec (CommRingCat.of R) ⟶ X)
    (hP : P ≫ π = sp i) : P ≫ f = sp F ≫ P := by
  obtain ⟨G, hG, e⟩ := h.affine R i hi P hP
  rwa [show F = G from RingHom.ext fun a ↦ (hF a).trans (hG a).symm]

/-- Descent to an invariant closed subscheme only uses monicity. -/
theorem restrict (h : Reduces π f p Q) (j : Z ⟶ X) [Mono j] (φ : Z ⟶ Z)
    (he : φ ≫ j = j ≫ f) : Reduces (j ≫ π) φ p Q where
  «over» := by rw [← Category.assoc, he, Category.assoc, h.over]
  affine R _ i hi P hP := by
    obtain ⟨F, hF, e⟩ := h.affine R i hi (P ≫ j) (by rw [Category.assoc, hP])
    refine ⟨F, hF, (cancel_mono j).mp ?_⟩
    rw [Category.assoc, he, ← Category.assoc, Category.assoc (sp F), e]

lemma comp (hf : Reduces π f p Q) (hg : Reduces π g p N) :
    Reduces π (f ≫ g) p (Q * N) where
  «over» := by rw [Category.assoc, hg.over, hf.over]
  affine R _ i hi P hP := by
    obtain ⟨F, hF, eF⟩ := hf.affine R i hi P hP
    obtain ⟨G, hG, eG⟩ := hg.affine R i hi P hP
    refine ⟨F.comp G, fun a ↦ ?_, ?_⟩
    · rw [RingHom.comp_apply, hG, map_pow, hF, pow_mul]
    · rw [← Category.assoc, eF, Category.assoc, eG, sp_comp, Category.assoc]

lemma pow {f : End X} (h : Reduces π f p Q) (n : ℕ) : Reduces π (f ^ n) p (Q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_def, pow_zero]
    refine ⟨Category.id_comp _, fun R _ _ _ P _ ↦ ⟨RingHom.id _, fun a ↦ (pow_one a).symm, ?_⟩⟩
    change P ≫ 𝟙 X = Spec.map (𝟙 _) ≫ P
    rw [Spec.map_id, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', End.mul_def, pow_succ]
    exact ih.comp h

/-- Test on the residue field of an arbitrary point, not just a closed point. -/
theorem apply_eq (h : Reduces π f p Q) {x : X} (hx : p ∈ (π x).asIdeal) : f x = x := by
  let t : Spec (X.residueField x) := ⟨⊥, inferInstance⟩
  obtain ⟨i, hi⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ π)
  have he : Spec.map i t = π x := by
    rw [hi, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← he] at hx
  obtain ⟨F, _, e⟩ := h.affine _ i.hom hx (X.fromSpecResidueField x) hi.symm
  have eq := congrArg (fun m : Spec (X.residueField x) ⟶ X ↦ m t) e
  rwa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at eq

theorem preimage_singleton (h : Reduces π f p Q) {x : X} (hx : p ∈ (π x).asIdeal) :
    f ⁻¹' {x} = {x} := by
  ext y
  change f y = x ↔ y = x
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy.symm ▸ h.apply_eq hx⟩
  have he : π y = π x := by rw [← h.over, Scheme.Hom.comp_apply, hy, h.over]
  exact (h.apply_eq (x := y) (he.symm ▸ hx)).symm.trans hy

/-- On a monomorphic affine source (in particular the local scheme), test
on its quotient by the image of `p`, without discarding nilpotents. -/
theorem congr (h : Reduces π f p Q) {A : Type} [CommRing A]
    (e : Spec (CommRingCat.of A) ⟶ X) [Mono e] (i : O →+* A) (hi : e ≫ π = sp i)
    (φ : A →+* A) (hφ : sp φ ≫ e = e ≫ f) (a : A) :
    φ a - a ^ Q ∈ Ideal.span {i p} := by
  let r := Ideal.Quotient.mk (Ideal.span {i p})
  have hr : (r.comp i) p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨F, hF, hP⟩ := h.affine _ (r.comp i) hr (sp r ≫ e) (by
    rw [Category.assoc, hi, sp_comp])
  have he : r.comp φ = F.comp r := by
    apply sp_inj
    rw [← cancel_mono e, sp_comp, sp_comp, Category.assoc, hφ, Category.assoc]
    rwa [Category.assoc] at hP
  apply Ideal.Quotient.eq.mp
  exact (RingHom.congr_fun he a).trans ((hF _).trans (map_pow r a _).symm)

end Reduces

variable {K : Type} [Field K] [NumberField K]

/-- Iterate on the original scheme before requiring Frobenius to fix the
extended coefficient field. -/
private lemma prime_pow_affine (Y : Model K) (v : Place K) {R : Type} [CommRing R]
    (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i)
    (P : Spec (CommRingCat.of R) ⟶ Y.X) (hP : P ≫ Y.π = sp i) (n : ℕ) :
    ∃ F : R →+* R, (∀ a, F a = a ^ (norm v ^ n)) ∧
      P ≫ Y.ψ (primeId v ^ n) = sp F ≫ P := by
  obtain ⟨F, hF⟩ := exists_frobenius v i hi
  have he := Y.frobenius v R i hi F hF P hP
  induction n with
  | zero =>
    refine ⟨RingHom.id _, fun a ↦ by simp, ?_⟩
    change P ≫ Y.ψ (primeId v ^ 0) = Spec.map (𝟙 _) ≫ P
    rw [pow_zero, Y.one, Spec.map_id, Category.id_comp, Category.comp_id]
  | succ n ih =>
    obtain ⟨G, hG, e⟩ := ih
    refine ⟨G.comp F, fun a ↦ ?_, ?_⟩
    · rw [RingHom.comp_apply, hF, map_pow, hG, pow_succ, pow_mul]
    · rw [pow_succ, Y.mul, ← Category.assoc, e, Category.assoc, he, sp_comp, Category.assoc]

variable [IsLocalRing O]

/-- A multiple of the residue degree acts trivially on the new coefficients. -/
lemma residue_pow_of_dvd (v : Place K) {e n : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) (hd : e ∣ n) (x : ResidueField O) :
    x ^ (norm v ^ n) = x := by
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓞 K ⧸ v.asIdeal)).ne')
  let := Fintype.ofFinite (ResidueField O)
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul, ← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_pow m x

/-- The base-changed ideal operator is absolute Frobenius modulo the
uniformizer whenever its exponent is divisible by the residue degree.
Neither properness nor completeness is needed for this identity. -/
theorem baseEnd_reduces_of_dvd (Y : Model K) (v : Place K) (j : 𝓞 K →+* O)
    (hv : v.asIdeal ≤ RingHom.ker ((residue O).comp j))
    {p : O} (hp : maximalIdeal O = Ideal.span {p}) {e n : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) (hd : e ∣ n) :
    Reduces (pullback.snd Y.π (sp j)) (Y.baseEnd (sp j) (primeId v ^ n)) p (norm v ^ n) where
  «over» := Y.baseEnd_snd _ _
  affine R _ i hi P hP := by
    have hm : maximalIdeal O ≤ RingHom.ker i := by
      rw [hp, Ideal.span_singleton_le_iff_mem]
      exact hi
    have hv' : v.asIdeal ≤ RingHom.ker (i.comp j) := fun x hx ↦
      hm ((residue_eq_zero_iff (j x)).mp (hv hx))
    obtain ⟨F, hF, he⟩ := prime_pow_affine Y v (i.comp j) hv' (P ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hP, sp_comp]) n
    have hFi : F.comp i = i := by
      ext a
      rw [RingHom.comp_apply, hF, ← map_pow, ← sub_eq_zero, ← map_sub]
      apply hm
      rw [← residue_eq_zero_iff, map_sub, map_pow, residue_pow_of_dvd v hcard hd, sub_self]
    refine ⟨F, hF, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Y.baseEnd_fst, ← Category.assoc, he, Category.assoc]
    · rw [Category.assoc, Y.baseEnd_snd, Category.assoc, hP, ← sp_comp, hFi]

theorem baseEnd_reduces (Y : Model K) (v : Place K) (j : 𝓞 K →+* O)
    (hv : v.asIdeal ≤ RingHom.ker ((residue O).comp j))
    {p : O} (hp : maximalIdeal O = Ideal.span {p}) {e : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) :
    Reduces (pullback.snd Y.π (sp j)) (Y.baseEnd (sp j) (primeId v ^ e)) p (norm v ^ e) :=
  baseEnd_reduces_of_dvd Y v j hv hp hcard (dvd_refl _)

#print axioms Reduces.restrict
#print axioms Reduces.pow
#print axioms Reduces.preimage_singleton
#print axioms Reduces.congr
#print axioms baseEnd_reduces_of_dvd
#print axioms baseEnd_reduces

end TorsionFields.Geometry.Disk
