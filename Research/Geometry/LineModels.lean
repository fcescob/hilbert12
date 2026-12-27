import Research.Geometry.LineAtlas
import Research.Geometry.LineProper
import Research.Geometry.LineDim
import Research.Geometry.LineExtension
import Research.Geometry.LinePoints

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

namespace Line

/-- Commutation is determined by the polynomial law on the first chart. -/
theorem Extends.commute {A : Type} [CommRing A] [IsDomain A] {L : Line A} [IsSeparated L.π]
    {P Q : A[X]} {m n : ℕ} {f g : L.X ⟶ L.X} (hf : L.Extends P m f) (hg : L.Extends Q n g)
    (hc : P.comp Q = Q.comp P) : f ≫ g = g ≫ f := by
  refine L.hom_ext (by rw [Category.assoc, hg.over, hf.over])
    (by rw [Category.assoc, hf.over, hg.over]) ?_
  have he : polyPoint C (Polynomial.X : A[X]) = 𝟙 _ := by
    have h : eval₂RingHom C (Polynomial.X : A[X]) = RingHom.id _ :=
      RingHom.ext fun _ => eval₂_C_X
    rw [polyPoint, h, CommRingCat.ofHom_id, Spec.map_id]
  have hl : L.leftPt C Polynomial.X = L.l := by rw [leftPt, he, Category.id_comp]
  rw [← hl, ← Category.assoc, ← Category.assoc, hf.left, hg.left, hg.left, hf.left,
    ← eval₂_comp, ← eval₂_comp, hc]

section Frobenius
variable (v : Place K) {R : Type} [CommRing R]

/-- The power map is a homomorphism on every residue algebra, including the
zero ring and the affine rings of the open subsets used below. -/
private lemma exists_power (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i) :
    ∃ G : R →+* R, ∀ x, G x = x ^ norm v := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨RingHom.id _, fun _ => Subsingleton.elim _ _⟩
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let := Ideal.Quotient.field v.asIdeal
  obtain ⟨p, hp, e, hprime, he⟩ := FiniteField.card' (𝓞 K ⧸ v.asIdeal)
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP R p := CharP.of_ringHom_of_ne_zero (Ideal.Quotient.lift v.asIdeal i hi)
    p hprime.ne_zero
  refine ⟨iterateFrobenius R p e, fun x => ?_⟩
  rw [iterateFrobenius_def, norm, Nat.card_eq_fintype_card, he]

private lemma power_polyPoint (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i)
    (F : R →+* R) (hF : ∀ x, F x = x ^ norm v) (s : R) :
    Spec.map (CommRingCat.ofHom F) ≫ polyPoint i s = polyPoint i (s ^ norm v) := by
  rw [polyPoint, polyPoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change F (eval₂ i s (C a)) = eval₂ i (s ^ norm v) (C a)
    rw [eval₂_C, hF, eval₂_C]
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    let := Ideal.Quotient.field v.asIdeal
    let j := Ideal.Quotient.lift v.asIdeal i hi
    let x := Ideal.Quotient.mk v.asIdeal a
    change j x ^ norm v = j x
    rw [← _root_.map_pow, norm, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · change F (eval₂ i s Polynomial.X) = eval₂ i (s ^ norm v) Polynomial.X
    rw [eval₂_X, hF, eval₂_X]

variable (L : Line (𝓞 K)) {ψ : L.X ⟶ L.X}

/-- Restrict the test to a chart by pullback, then cover the pullback by
affines. Power maps commute with the restriction homomorphisms. -/
private lemma frobenius_chart (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i)
    (F : R →+* R) (hF : ∀ x, F x = x ^ norm v)
    (T : affine R ⟶ L.X) (hT : T ≫ L.π = Spec.map (CommRingCat.ofHom i))
    (j : affine (𝓞 K)[X] ⟶ L.X) (hj : j ≫ L.π = Spec.map (CommRingCat.ofHom C))
    (hψ : ∀ (S : Type) [CommRing S] (k : 𝓞 K →+* S), v.asIdeal ≤ RingHom.ker k →
      ∀ s, (polyPoint k s ≫ j) ≫ ψ = polyPoint k (s ^ norm v) ≫ j) :
    pullback.fst T j ≫ T ≫ ψ = pullback.fst T j ≫ Spec.map (CommRingCat.ofHom F) ≫ T := by
  have restrict (S : CommRingCat.{0}) (a : Spec S ⟶ affine R) (b : Spec S ⟶ affine (𝓞 K)[X])
      (hab : a ≫ T = b ≫ j) : a ≫ T ≫ ψ = a ≫ Spec.map (CommRingCat.ofHom F) ≫ T := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    obtain ⟨χ, rfl⟩ := Spec.map_surjective b
    let k := φ.hom.comp i
    have hk : v.asIdeal ≤ RingHom.ker k := by
      intro x hx
      change φ.hom (i x) = 0
      rw [show i x = 0 from hi hx, map_zero]
    have hc : χ.hom.comp C = k := by
      have he := congrArg (· ≫ L.π) hab.symm
      rw [Category.assoc, Category.assoc, hj, hT, ← Spec.map_comp, ← Spec.map_comp] at he
      exact CommRingCat.hom_ext_iff.mp (Spec.map_injective he)
    let s := χ.hom Polynomial.X
    have hb : Spec.map χ = polyPoint k s := by
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact Polynomial.ringHom_ext' (hc.trans (eval₂RingHom_comp_C k s).symm) (eval₂_X k s).symm
    obtain ⟨G, hG⟩ := exists_power v k hk
    have ha : Spec.map φ ≫ Spec.map (CommRingCat.ofHom F) =
        Spec.map (CommRingCat.ofHom G) ≫ Spec.map φ := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x => ?_
      change φ.hom (F x) = G (φ.hom x)
      rw [hF, hG, _root_.map_pow]
    rw [hb] at hab
    rw [← Category.assoc, hab, hψ S k hk, ← Category.assoc, ha, Category.assoc, hab,
      ← Category.assoc, power_polyPoint v k hk G hG]
  let 𝒰 := (pullback T j : Scheme).affineOpenCover
  refine Scheme.Cover.hom_ext 𝒰.openCover _ _ fun x => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact restrict (𝒰.X x) (𝒰.f x ≫ pullback.fst T j) (𝒰.f x ≫ pullback.snd T j)
    (by rw [Category.assoc, Category.assoc, pullback.condition])

omit [NumberField K] in
private lemma map_power {P : (𝓞 K)[X]}
    (hr : P.map (Ideal.Quotient.mk v.asIdeal) = Polynomial.X ^ norm v)
    (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i) : P.map i = Polynomial.X ^ norm v := by
  let k := Ideal.Quotient.lift v.asIdeal i hi
  have h := congrArg (Polynomial.map k) hr
  rw [map_map, Polynomial.map_pow, map_X] at h
  exact h

/-- Reduction of a polynomial of unchanged degree to `X^q` forces the
reciprocal denominator to reduce to `1` on the entire second chart. -/
theorem Extends.frobeniusAt {P : (𝓞 K)[X]} (h : L.Extends P (norm v) ψ)
    (hd : P.natDegree = norm v)
    (hr : P.map (Ideal.Quotient.mk v.asIdeal) = Polynomial.X ^ norm v) :
    FrobeniusAt L.π ψ v := by
  intro R _ i hi F hF T hT
  let 𝒰 : L.X.OpenCover.{0} := Scheme.Cover.mkOfCovers Bool (fun _ => affine (𝓞 K)[X])
    (fun b => bif b then L.l else L.r) (by
      intro x
      rcases Set.eq_univ_iff_forall.mp L.cover x with hx | hx
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩) (by
      rintro (_ | _)
      · exact L.ropen
      · exact L.lopen)
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ T) _ _ ?_
  rintro (_ | _)
  · refine frobenius_chart v L i hi F hF T hT L.r L.right ?_
    intro S _ k hk s
    have hd' : P.reverse.eval₂ k s = 1 := by
      rw [eval₂_eq_eval_map, reverse, ← reflect_map, hd, map_power v hr k hk,
        reflect_monomial, revAt_le le_rfl, tsub_self, pow_zero, eval_one]
    exact h.right S k s _ (by rw [hd']; exact isUnit_one) (by rw [hd', mul_one])
  · refine frobenius_chart v L i hi F hF T hT L.l L.left ?_
    intro S _ k hk s
    have he := h.left S k s
    rw [eval₂_eq_eval_map, map_power v hr k hk, eval_pow, eval_X] at he
    exact he

end Frobenius

/-- Commuting monic polynomial lifts on the affine line give a proper
integral model with the same prime actions on the projective line. -/
theorem exists_model (L : Line (𝓞 K)) (P : Place K → (𝓞 K)[X])
    (hm : ∀ v, (P v).Monic) (hc : ∀ v w, (P v).comp (P w) = (P w).comp (P v))
    (hr : ∀ v, (P v).map (Ideal.Quotient.mk v.asIdeal) = Polynomial.X ^ norm v) :
    ∃ Y : Model K, IsProper Y.π ∧ Y.dim = 1 ∧ ∃ e : L.X ≅ Y.X, e.hom ≫ Y.π = L.π ∧
      ∀ v, L.Extends (P v) (norm v) (e.hom ≫ Y.ψ (primeId v) ≫ e.inv) := by
  have hd (v) : (P v).natDegree = norm v := by
    rw [← (hm v).natDegree_map (Ideal.Quotient.mk v.asIdeal), hr, natDegree_X_pow]
  have hex (v) : ∃ f, L.Extends (P v) (norm v) f := by
    rw [← hd]
    exact L.extend _ (hm v) (by rw [hd]; exact Nat.card_pos)
  choose f hf using hex
  obtain ⟨ψ, hp, ho, hm', hπ⟩ := exists_idealAction_over f L.π
    (fun v w => (hf v).commute (hf w) (hc v w)) (fun v => (hf v).over)
  let Y : Model K := {
    X := L.X
    π := L.π
    ψ := ψ
    «over» := hπ
    one := ho
    mul := hm'
    frobenius := fun v => by
      rw [hp]
      exact (hf v).frobeniusAt v L (hd v) (hr v) }
  refine ⟨Y, L.isProper, L.generic_dim, Iso.refl L.X, Category.id_comp _, fun v => ?_⟩
  change L.Extends (P v) (norm v) (𝟙 _ ≫ ψ (primeId v) ≫ 𝟙 _)
  rw [Category.id_comp, Category.comp_id, hp]
  exact hf v

end Line

private lemma dickson_degree_monic {A : Type} [CommRing A] [Nontrivial A] (n : ℕ) :
    (dickson 1 (1 : A) n).natDegree = n ∧ (0 < n → (dickson 1 (1 : A) n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [dickson_zero]
    exact ⟨Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by simp)), by simp⟩
  | one => simp [monic_X]
  | more n hn hs =>
    have hm := hs.2 (Nat.succ_pos _)
    have hlt : (dickson 1 (1 : A) n).natDegree < (X * dickson 1 (1 : A) (n+1)).natDegree := by
      rw [natDegree_X_mul hm.ne_zero, hn.1, hs.1]
      omega
    rw [dickson_add_two, C_1, one_mul]
    refine ⟨?_, fun _ => (monic_X.mul hm).sub_of_left (degree_lt_degree hlt)⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_mul hm.ne_zero, hs.1]

private lemma dickson_reduction (v : Place K) :
    (dickson 1 (1 : 𝓞 K) (norm v)).map (Ideal.Quotient.mk v.asIdeal) = X ^ norm v := by
  have h := Rigidity.ProperRealization.ChebyshevLine.reduction (𝓞 K) v.asIdeal 0
  change MvPolynomial.map (Ideal.Quotient.mk v.asIdeal)
    ((dickson 1 (1 : 𝓞 K) (norm v)).homogenize (norm v)) = MvPolynomial.X (0 : Fin 2) ^ norm v at h
  rw [← homogenize_map] at h
  let g : Fin 2 → (𝓞 K ⧸ v.asIdeal)[X] := ![X, 1]
  have he := congrArg (MvPolynomial.aeval g) h
  rw [aeval_homogenize_of_eq_one (natDegree_map_le.trans (dickson_degree_monic _).1.le) g rfl,
    _root_.map_pow, MvPolynomial.aeval_X] at he
  simpa [g] using he

/-- The projective Dickson line realizes the real cyclotomic field. -/
theorem exists_real_model (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ Y : Model K, IsProper Y.π ∧ Y.dim = 1 ∧ Y.finiteField = realCyclotomic K := by
  obtain ⟨L⟩ := line_exists (𝓞 K)
  obtain ⟨Y, hp, hd, e, he, h⟩ := L.exists_model (fun v => dickson 1 1 (norm v))
    (fun v => (dickson_degree_monic _).2 Nat.card_pos)
    (fun v w => dickson_one_one_comp_comm _ _ _) dickson_reduction
  exact ⟨Y, hp, hd, L.finiteField_dickson Y e he h⟩

/-- The projective power line realizes the full cyclotomic field. -/
theorem exists_cyclotomic_model (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ Y : Model K, IsProper Y.π ∧ Y.dim = 1 ∧
      Y.finiteField = IntermediateField.adjoin K {z : ℂ | IsOfFinOrder z} := by
  obtain ⟨L⟩ := line_exists (𝓞 K)
  obtain ⟨Y, hp, hd, e, he, h⟩ := L.exists_model (fun v => X ^ norm v)
    (fun v => monic_X_pow _) (by
      intro v w
      rw [X_pow_comp, X_pow_comp, ← pow_mul, ← pow_mul, mul_comm])
    (fun v => by rw [Polynomial.map_pow, map_X])
  exact ⟨Y, hp, hd, L.finiteField_pow Y e he h⟩

#print axioms Line.Extends.frobeniusAt
#print axioms Line.exists_model
#print axioms exists_real_model
#print axioms exists_cyclotomic_model

end TorsionFields.Geometry
