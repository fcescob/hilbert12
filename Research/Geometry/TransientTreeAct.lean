import Research.Geometry.NormalPoint

/-! Return maps on the normalization of a single arithmetic subvariety.
Only the particular ideals acting on it must preserve the subvariety. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open VerticalBranch CoprimeLifting PlaceLocal TorsionFields.Rigidity.TowerLifting

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
  {x : Y.geometricFiber K} {a b : Id K} {v w : Place K}

lemma normalReturn_comm (ha : Y.geometricEnd K a x = x) (hb : Y.geometricEnd K b x = x) :
    Y.normalReturn ha ≫ Y.normalReturn hb = Y.normalReturn hb ≫ Y.normalReturn ha := by
  apply Y.poweredMap_ext
  rw [Category.assoc, Y.normalReturn_projection, ← Category.assoc, Y.normalReturn_projection,
    Category.assoc (Y.normalProjection x), ← Y.geometricEnd_mul,
    Category.assoc (Y.normalReturn hb), Y.normalReturn_projection, ← Category.assoc,
    Y.normalReturn_projection, Category.assoc (Y.normalProjection x), ← Y.geometricEnd_mul, mul_comm]

/-- Over the original number field the inertia degree is one, so there is
no need to first pass to an iterate of the prime operator. -/
theorem normalReturn_prime_expands [IsProper Y.π] (hv : Y.geometricEnd K (primeId v) x = x) :
    (∃ d : ℕ, degree (Y.normalReturn hv) = norm v ^ d) ∧ Expands (Y.normalReturn hv) := by
  have hw : v.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have he : v.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    have hl : 1 < norm v := by
      let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
      rw [norm, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact Nat.pow_right_injective hl
      ((Ideal.absNorm_pow_inertiaDeg v.asIdeal v.asIdeal).trans (pow_one _).symm)
  have h := Y.normalized_prime_expands (L := K) (x := x) v hw (r := 1) Nat.one_pos he.dvd
  simp only [pow_one] at h
  exact h hv

lemma normalReturn_prime_coprime [IsProper Y.π] (hv : Y.geometricEnd K (primeId v) x = x)
    (hw : Y.geometricEnd K (primeId w) x = x) (hc : (norm v).Coprime (norm w)) :
    (degree (Y.normalReturn hv)).Coprime (degree (Y.normalReturn hw)) := by
  obtain ⟨d, hd⟩ := (Y.normalReturn_prime_expands hv).1
  obtain ⟨e, he⟩ := (Y.normalReturn_prime_expands hw).1
  rw [hd, he]
  exact (hc.pow_left d).pow_right e

variable [Algebra K ℂ]

/-- Action of one returning ideal on complex branches over the chosen `K`-point. -/
def normalActOf (ha : Y.geometricEnd K a x = x) (q : Y.NormalPoint x) : Y.NormalPoint x :=
  ⟨q.val ≫ Y.normalReturn ha, by rw [Category.assoc, Y.normalReturn_over, q.property]⟩

@[simp]
lemma normalPush_normalActOf (ha : Y.geometricEnd K a x = x) (q : Y.NormalPoint x) :
    Y.normalPush (Y.normalActOf ha q) = Y.act a (Y.normalPush q) := by
  apply Subtype.ext
  change (q.val ≫ Y.normalReturn ha) ≫ Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K) =
    (q.val ≫ Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K)) ≫ Y.ψ a
  rw [Category.assoc, ← Category.assoc (Y.normalReturn ha), Y.normalReturn_projection,
    Category.assoc (Y.normalProjection x), geometricEnd, Y.baseEnd_fst]
  simp only [normalProjection, Category.assoc]

lemma normalActOf_commute (ha : Y.geometricEnd K a x = x) (hb : Y.geometricEnd K b x = x) :
    Function.Commute (Y.normalActOf ha) (Y.normalActOf hb) := by
  intro q
  apply Subtype.ext
  change (q.val ≫ Y.normalReturn hb) ≫ Y.normalReturn ha =
    (q.val ≫ Y.normalReturn ha) ≫ Y.normalReturn hb
  rw [Category.assoc, Category.assoc, Y.normalReturn_comm ha hb]

lemma normalActOf_iterate (ha : Y.geometricEnd K a x = x) (n : ℕ) (q : Y.NormalPoint x) :
    (Y.normalActOf ha)^[n] q = Y.normalActOf (Y.geometricEnd_pow_fixed ha n) q := by
  apply Subtype.ext
  change ((Y.normalActOf ha)^[n] q).val = q.val ≫ Y.normalReturn (Y.geometricEnd_pow_fixed ha n)
  rw [Y.normalReturn_pow ha]
  induction n generalizing q with
  | zero => rw [pow_zero, End.one_def, Category.comp_id]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, End.mul_def, ← Category.assoc]
    rfl

@[simp]
lemma normalPush_normalActOf_iterate (ha : Y.geometricEnd K a x = x) (n : ℕ) (q : Y.NormalPoint x) :
    Y.normalPush ((Y.normalActOf ha)^[n] q) = Y.act (a ^ n) (Y.normalPush q) := by
  rw [Y.normalActOf_iterate, Y.normalPush_normalActOf]

variable [IsProper Y.π]

/-- Lift the given complex-valued point at a prescribed preimage of its support. -/
theorem exists_normalActOf_at (ha : Y.geometricEnd K a x = x) (p : Y.NormalPoint x)
    (z : Y.normalComponent x) (hz : Y.normalReturn ha z = p.val (closedPoint ℂ)) :
    ∃ q : Y.NormalPoint x, Y.normalActOf ha q = p ∧ q.val (closedPoint ℂ) = z := by
  have := Y.normalReturn_finite ha
  let f := Y.normalReturn ha
  obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p.val)
    z (closedPoint ℂ) hz
  let g := pullback.snd f p.val
  have : IsLocallyArtinian (pullback f p.val) := .of_locallyQuasiFinite g
  have hclosed : IsClosed {t} := isClosed_singleton
  let q := pointOfClosedPoint g t hclosed ≫ pullback.fst f p.val
  have hq : q ≫ f = p.val := by
    unfold q
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  have hb : q ≫ Y.normalBase x = sp (algebraMap K ℂ) := by
    rw [← Y.normalReturn_over ha, ← Category.assoc, show q ≫ Y.normalReturn ha = _ from hq,
      p.property]
  refine ⟨⟨q, hb⟩, Subtype.ext hq, ?_⟩
  exact (congrArg (pullback.fst f p.val)
    (pointOfClosedPoint_apply g t hclosed (closedPoint ℂ))).trans ht

theorem normalActOf_surjective (ha : Y.geometricEnd K a x = x) :
    Function.Surjective (Y.normalActOf ha) := by
  intro p
  have := Y.normalReturn_finite ha
  let f := Y.normalReturn ha
  have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  obtain ⟨z, hz⟩ := f.surjective (p.val (closedPoint ℂ))
  obtain ⟨q, hq, -⟩ := Y.exists_normalActOf_at ha p z hz
  exact ⟨q, hq⟩

lemma finite_normalActOf_fiber (ha : Y.geometricEnd K a x = x) (p : Y.NormalPoint x) :
    (Y.normalActOf ha ⁻¹' {p}).Finite := by
  have := Y.normalReturn_finite ha
  have := finite_point_fiber (Y.normalReturn ha) p.val
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun q => (⟨q.val.val, congrArg Subtype.val
    (show Y.normalActOf ha q.val = p from q.property)⟩ :
    {r : Sp ℂ ⟶ Y.normalComponent x // r ≫ Y.normalReturn ha = p.val})) ?_
  intro q r h
  have e := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext e)

theorem normalActOf_coprimeLift (ha : Y.geometricEnd K a x = x) (hb : Y.geometricEnd K b x = x)
    (cop : (degree (Y.normalReturn ha)).Coprime (degree (Y.normalReturn hb))) :
    CoprimeLift (Y.normalActOf ha) (Y.normalActOf hb) := by
  have := Y.normalReturn_finite ha
  have := Y.normalReturn_finite hb
  intro u v e
  obtain ⟨w, hw, hw'⟩ := CoprimeLifting.square (Y.normalBase x) (normalVariety_integrallyClosed _)
    _ _ _ _ (Y.normalReturn_comm hb ha) cop u.val v.val (congrArg Subtype.val e)
  refine ⟨⟨w, ?_⟩, Subtype.ext hw, Subtype.ext hw'⟩
  rw [← Y.normalReturn_over hb, ← Category.assoc, hw, u.property]

theorem normalActOf_prime_coprimeLift (hv : Y.geometricEnd K (primeId v) x = x)
    (hw : Y.geometricEnd K (primeId w) x = x) (hc : (norm v).Coprime (norm w)) :
    CoprimeLift (Y.normalActOf hv) (Y.normalActOf hw) :=
  Y.normalActOf_coprimeLift hv hw (Y.normalReturn_prime_coprime hv hw hc)

theorem normalActOf_prime_tree_subset_periodicPts (hv : Y.geometricEnd K (primeId v) x = x)
    (hw : Y.geometricEnd K (primeId w) x = x) (hc : (norm v).Coprime (norm w))
    {q : Y.NormalPoint x} (hp : q ∈ Function.periodicPts (Y.normalActOf hw)) :
    Tree (Y.normalActOf hv) q ⊆ Function.periodicPts (Y.normalActOf hw) :=
  (Y.normalActOf_prime_coprimeLift hv hw hc).tree_subset_periodicPts (Y.normalActOf_commute hv hw)
    (Y.finite_normalActOf_fiber hv) hp

#print axioms normalReturn_prime_expands
#print axioms normalPush_normalActOf_iterate
#print axioms normalActOf_surjective
#print axioms normalActOf_coprimeLift
#print axioms normalActOf_prime_tree_subset_periodicPts
end TorsionFields.Geometry.Model
