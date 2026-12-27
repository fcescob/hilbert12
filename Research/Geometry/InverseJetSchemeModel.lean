import Research.Geometry.InverseJetScheme

/-! Return from jets to the actual ideal action. The return exponent need not
be divisible by the residue degree: multiplying by that degree is only used
to establish the singleton fibre property. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum

variable {K : Type} [Field K] [NumberField K] {O : Type} [CommRing O]
  {g : Spec (CommRingCat.of O) ⟶ Base K} {v : Place K}

lemma Disk.exists_residue_degree_of_closedPoint [IsLocalRing O] [Finite (ResidueField O)]
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩) :
    ∃ d : ℕ, 0 < d ∧ Nat.card (ResidueField O) = norm v ^ d := by
  obtain ⟨j, rfl⟩ := Spec.map_surjective g
  let := Ideal.Quotient.field v.asIdeal
  let i : (𝓞 K ⧸ v.asIdeal) →+* ResidueField O :=
    Ideal.Quotient.lift v.asIdeal ((residue O).comp j.hom) fun a ha =>
      (residue_eq_zero_iff _).mpr ((congrArg PrimeSpectrum.asIdeal hv).ge ha)
  let := i.toAlgebra
  have : Module.Finite (𝓞 K ⧸ v.asIdeal) (ResidueField O) := Module.Finite.of_finite
  exact ⟨Module.finrank (𝓞 K ⧸ v.asIdeal) (ResidueField O), Module.finrank_pos,
    Module.natCard_eq_pow_finrank⟩

namespace Model
variable {Y : Model K} {r : ℕ} {y : ↥(pullback Y.π g)}

lemma baseEnd_pow (Y : Model K) {S : Scheme.{0}} (g : S ⟶ Base K) (a : Id K) (n : ℕ) :
    End.of (Y.baseEnd g a) ^ n = Y.baseEnd g (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, End.one_def, pow_zero, Y.baseEnd_one]
  | succ n ih => rw [pow_succ', End.mul_def, ih, pow_succ, Y.baseEnd_mul]

variable [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]

/-- At a fixed reduction a prime power has a singleton fibre, even if it
acts on the special fibre by relative rather than absolute Frobenius. -/
theorem preimage_singleton_prime_return
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hy : pullback.snd Y.π g y = closedPoint O) (hf : Y.baseEnd g (primeId v ^ r) y = y) :
    Y.baseEnd g (primeId v ^ r) ⁻¹' {y} = {y} := by
  obtain ⟨d, hd, hc⟩ := exists_residue_degree_of_closedPoint hv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hred := baseEnd_reduces_of_closedPoint Y v g hv hp.maximalIdeal_eq hc (Nat.dvd_mul_left _ r)
  have hs : p ∈ (pullback.snd Y.π g y).asIdeal := by
    rw [hy]
    change p ∈ maximalIdeal O
    rw [hp.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  have hfix (m : ℕ) : Y.baseEnd g ((primeId v ^ r) ^ m) y = y := by
    induction m with
    | zero => rw [pow_zero, Y.baseEnd_one]; rfl
    | succ m ih => rw [pow_succ, Y.baseEnd_mul, Scheme.Hom.comp_apply, ih, hf]
  ext x
  change Y.baseEnd g (primeId v ^ r) x = y ↔ x = y
  refine ⟨fun hx => ?_, fun h => h.symm ▸ hf⟩
  change x ∈ ({y} : Set ↥(pullback Y.π g))
  rw [← hred.preimage_singleton hs]
  change Y.baseEnd g (primeId v ^ (r * k.succ)) x = y
  rw [pow_mul, pow_succ', Y.baseEnd_mul, Scheme.Hom.comp_apply, hx, hfix]

variable [IsPrecomplete (maximalIdeal O) O] [IsProper Y.π]
  [IsReduced (pullback Y.π g)] [IsDominant (Y.baseEnd g (primeId v ^ r))]
  {z : Spec (CommRingCat.of O) ⟶ pullback Y.π g}
  {ι : Type*} {l : Filter ι} {a : ι → Id K} {L : Type} [Field L] [Algebra K L]
  {j : O →+* L} {P : Y.Pt L} {n : ℕ}
  (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
  (hz : z ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
  (hy : z (closedPoint O) = y) (ha : ∀ i, Y.baseEnd g (a i) y = y)
  (h : JetsTendstoId (sectionPrime z y hy) l (fun i => loop (Y.baseEnd g (a i)) y (ha i)))
  (hj : Function.Injective j)
  (hP : (Y.act ((primeId v ^ r) ^ n) P).val = sp j ≫ z ≫ pullback.fst Y.π g)
include hv hz hzf hy ha h hj hP

/-- Every recurring image of the inverse point is itself. The base embedding
into the test field is arbitrary; its compatibility with the generic point
is forced by the inverse equation. -/
theorem eq_of_jets_on_inverse {B : Y.Pt L} (hB : ∃ᶠ i in l, Y.act (a i) P = B) : B = P := by
  have := isFinite_prime_return (Y := Y) (j := 𝟙 (pullback Y.π g)) (r := r)
    (f := Y.baseEnd g (primeId v ^ r)) hv (by rw [Category.comp_id, Category.id_comp])
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π g)
  have hs : pullback.snd Y.π g y = closedPoint O := by
    rw [← hy]
    exact congrArg (fun b : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O) => b (closedPoint O)) hz
  have hf : Y.baseEnd g (primeId v ^ r) y = y := by
    rw [← hy]
    exact congrArg (fun b : Spec (CommRingCat.of O) ⟶ pullback Y.π g => b (closedPoint O)) hzf
  have hg : genericMap K L = sp j ≫ g := by
    rw [← (Y.act ((primeId v ^ r) ^ n) P).property, hP, Category.assoc, Category.assoc,
      pullback.condition, ← Category.assoc z, hz, Category.id_comp]
  let T (W : Y.Pt L) := pullback.lift W.val (sp j) (W.property.trans hg)
  have hfst (W : Y.Pt L) : T W ≫ pullback.fst Y.π g = W.val := pullback.lift_fst ..
  have hsnd (W : Y.Pt L) : T W ≫ pullback.snd Y.π g = sp j := pullback.lift_snd ..
  have hn : T P ≫ End.of (Y.baseEnd g (primeId v ^ r)) ^ n = sp j ≫ z := by
    rw [Y.baseEnd_pow]
    apply pullback.hom_ext
    · rw [Category.assoc, Y.baseEnd_fst, ← Category.assoc, hfst, Category.assoc]
      exact hP
    · rw [Category.assoc, Y.baseEnd_snd, hsnd, Category.assoc, hz, Category.comp_id]
  have he : T B = T P := by
    refine Disk.eq_of_jets_on_inverse (Y.baseEnd_snd g _) (preimage_singleton_prime_return hv hs hf)
      hz hzf hy ha h hj hn (hB.mono fun i hi => ?_)
    apply pullback.hom_ext
    · rw [Category.assoc, Y.baseEnd_fst, ← Category.assoc, hfst, hfst]
      exact congrArg Subtype.val hi
    · rw [Category.assoc, Y.baseEnd_snd, hsnd, hsnd]
  apply Subtype.ext
  rw [← hfst, he, hfst]

/-- For a positive return the inverse point has finite joint orbit. Thus
convergence on jets forces eventual pointwise fixation, not merely uniqueness
of a recurring value. -/
theorem eventually_act_of_jets_on_inverse (hr : 0 < r) :
    ∀ᶠ i in l, Y.act (a i) P = P := by
  let b := (primeId v ^ r) ^ n
  have hroot : Y.act (primeId v ^ r) (Y.act b P) = Y.act b P := by
    apply Subtype.ext
    change (Y.act b P).val ≫ Y.ψ (primeId v ^ r) = (Y.act b P).val
    rw [show (Y.act b P).val = _ from hP, Category.assoc, Category.assoc, ← Y.baseEnd_fst,
      ← Category.assoc z, hzf]
  have hfin : (Set.range fun c => Y.act c P).Finite := by
    apply finiteOrbit_of_act Y (a := b)
    refine (Y.finite_return_points v hr).subset ?_
    rintro _ ⟨c, rfl⟩
    exact (Y.act_comm _ _ _).trans (congrArg (Y.act c) hroot)
  by_contra hn
  have hbad : ∃ᶠ i in l, ∃ B ∈ Set.range (fun c => Y.act c P), Y.act (a i) P = B ∧ B ≠ P :=
    (not_eventually.mp hn).mono fun i hi => ⟨_, ⟨a i, rfl⟩, rfl, hi⟩
  obtain ⟨B, _, hB⟩ := hfin.frequently_exists.mp hbad
  have he := eq_of_jets_on_inverse hv hz hzf hy ha h hj hP (hB.mono fun _ hi => hi.1)
  obtain ⟨_, _, hne⟩ := hB.exists
  exact hne he

#print axioms preimage_singleton_prime_return
#print axioms eq_of_jets_on_inverse
#print axioms eventually_act_of_jets_on_inverse
end Model
end TorsionFields.Geometry
