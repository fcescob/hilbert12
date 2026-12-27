import Research.Geometry.CMCompareFactor
import Research.Geometry.CMResidues
import Research.Geometry.CMClosedTorsion

/-! Relative maps on a good model prescribed by a Galois automorphism and
an integral finite idèle acting on every torsion level. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical MonoidalCategory
set_option maxHeartbeats 1000000

variable {E : Type} [Field E] [CMType E]

/-- The torsion of one marked complex fibre detects equality of maps out of
the entire model when their composites with a separated morphism agree. -/
theorem GoodModel.hom_ext_torsion {L : Type} [Field L] [NumberField L] {η : L →+* ℂ}
    (G : GoodModel E L η) {Y Z : Scheme.{0}} (i : Y ⟶ Z) [IsSeparated i]
    {f g : G.A.left ⟶ Y} (base : f ≫ i = g ≫ i)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      P.left ≫ G.q.left ≫ f = P.left ≫ G.q.left ≫ g) : f = g := by
  have := G.q_dominant
  apply ModelDescent.hom_ext_of_dominant i base G.q.left
  have dense := dense_prime_to_char_torsion (relativeDimension_of_uniformisation G.u)
    (fun n hn ↦ by rw [G.u.card_torsion (Nat.cast_ne_zero.mp hn), Nat.mul_comm])
  refine ext_of_fromSpecResidueField_eq (X := G.X.left) _ _ i _ dense ?_
    (by rw [Category.assoc, Category.assoc, base])
  rintro _ ⟨P, ⟨n, hn, hP⟩, rfl⟩
  let t : Spec (.of ℂ) ⟶ G.X.left := P.left
  let k := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t))
  have e : k ≫ G.X.left.fromSpecResidueField (WeakNeron.ProperTorsion.RationalPoint.pt P) = t :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ℂ G.X.left t
  have et (v : G.X.left ⟶ Y) :
      k ≫ G.X.left.fromSpecResidueField (WeakNeron.ProperTorsion.RationalPoint.pt P) ≫ v = t ≫ v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) e)
  exact (cancel_epi k).mp ((et _).trans ((h n (Nat.cast_ne_zero.mp hn) P hP).trans (et _).symm))

variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  [NumberField L] [IsGalois K L] (G : GoodModel E L L.val.toRingHom)

/-- The action uses the actual projection from the marked fibre. In particular
its target moves with the restriction of the automorphism to `L`. -/
def Acts (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup E) (hx : Integral x) (f : G.A.left ⟶ G.A.left) : Prop :=
  RelativeLinear (𝓞 E) G.A G.A (baseAut (γ.restrictNormal L)) f ∧
  ∀ (n : ℕ) (hn : n ≠ 0) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0),
    P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ (residueAction hx hn hP).left ≫ G.q.left

namespace Acts

theorem id : Acts G 1 1 .one (𝟙 _) := by
  have res : (1 : Gal(ℂ/K)).restrictNormal L = 1 := map_one (AlgEquiv.restrictNormalHom L)
  have sp : specMap (1 : Gal(ℂ/K)).toRingHom = 𝟙 _ := Spec.map_id _
  constructor
  · rw [res, baseAut_one, ← G.mulMap_one]
    exact G.mulMap_linear 1
  · intro n hn P hP
    rw [sp, Category.id_comp, Category.comp_id, residueAction_one]

variable {G} {γ δ : Gal(ℂ/K)} {x y : FiniteIdeleGroup E} {hx : Integral x} {hy : Integral y}
  {f g : G.A.left ⟶ G.A.left}

theorem comp (hf : Acts G γ x hx f) (hg : Acts G δ y hy g) :
    Acts G (γ * δ) (x * y) (hx.mul hy) (f ≫ g) := by
  have res : (γ * δ).restrictNormal L = γ.restrictNormal L * δ.restrictNormal L :=
    map_mul (AlgEquiv.restrictNormalHom L) γ δ
  have sp : specMap (γ * δ).toRingHom = specMap γ.toRingHom ≫ specMap δ.toRingHom := by
    symm
    exact ModelDescent.spMap_comp_eq rfl
  constructor
  · rw [res, baseAut_mul]
    exact hf.1.comp hg.1
  · intro n hn P hP
    rw [reassoc_of% hf.2 n hn P hP, hg.2 n hn _ (residueAction_killed hx hn hP),
      sp, Category.assoc, ← residueAction_mul]
    simp only [mul_comm y x]

theorem unique (hf : Acts G γ x hx f) (hg : Acts G γ x hx g) : f = g :=
  G.hom_ext_torsion G.A.hom (hf.1.over.trans hg.1.over.symm)
    fun n hn P hP ↦ (hf.2 n hn P hP).trans (hg.2 n hn P hP).symm

end Acts

lemma specMap_complexPoint_restrictNormal (γ : Gal(ℂ/K)) :
    specMap γ.toRingHom ≫ complexPoint L.val.toRingHom =
      complexPoint L.val.toRingHom ≫ baseAut (γ.restrictNormal L) := by
  rw [complexPoint_baseAut]
  exact ModelDescent.spMap_comp_eq (RingHom.ext fun a ↦ (γ.restrictNormal_commutes L (a : L)).symm)

variable {G}

/-- The scalar identity after one backward comparison suffices to realize the
corrected action globally, including torsion at comparison denominators. -/
theorem Comparisons.exists_acts (C : Comparisons K G) (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup E)
    (hx : Integral x) (a : 𝓞 E)
    (hback : ∀ (n : ℕ) (hn : n ≠ 0) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0),
      specMap γ.toRingHom ≫ (residueAction hx hn hP).left ≫ G.q.left ≫
        C.back (γ.restrictNormal L) = (a • P).left ≫ G.q.left) :
    ∃ f : G.A.left ⟶ G.A.left, Acts G γ x hx f ∧ f ≫ C.back (γ.restrictNormal L) = G.mulMap a := by
  let T (P : 𝟙_ _ ⟶ G.X) : 𝟙_ _ ⟶ G.X :=
    if h : addOrderOf P ≠ 0 then residueAction hx h (addOrderOf_nsmul_eq_zero P) else 0
  have act (n : ℕ) (hn : n ≠ 0) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0) :
      T P = residueAction hx hn hP := by
    have ord := (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hP⟩).addOrderOf_pos
    unfold T
    rw [dite_eq_left ord.ne']
    exact residueAction_independent hx _ _ _ _
  let F (P : 𝟙_ _ ⟶ G.X) := specMap γ.toRingHom ≫ (T P).left ≫ G.q.left
  let σ := γ.restrictNormal L
  have back (n : ℕ) (hn : 0 < n) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0) :
      F P ≫ C.back σ = (a • P).left ≫ G.q.left := by
    unfold F
    rw [act n hn.ne' P hP, Category.assoc, Category.assoc, hback]
  have tors (n : ℕ) (hn : 0 < n) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0) :
      F P ≫ (n • 𝟙 G.A).left = (complexPoint L.val.toRingHom ≫ baseAut σ) ≫
        (0 : 𝟙_ _ ⟶ G.A).left := by
    have zero := G.cartesian.pullSection_comp (0 : 𝟙_ _ ⟶ G.A)
    rw [map_zero] at zero
    unfold F
    rw [Category.assoc, Category.assoc, ← G.mulMap_natCast, G.complexPoint_mulMap,
      Nat.cast_smul_eq_nsmul, act n hn.ne' P hP, residueAction_killed, zero,
      ← Category.assoc, specMap_complexPoint_restrictNormal]
  have mul (n : ℕ) (hn : 0 < n) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0) (m : ℕ) (_ : 0 < m) :
      F (m • P) = F P ≫ (m • 𝟙 G.A).left := by
    have hPm : n • (m • P) = 0 := by rw [smul_comm, hP, smul_zero]
    have hm : residueAction hx hn.ne' hPm = m • residueAction hx hn.ne' hP := by
      simpa only [Nat.cast_smul_eq_nsmul] using residueAction_smul hx hn.ne' hP (m : 𝓞 E)
    unfold F
    rw [act n hn.ne' _ hPm, act n hn.ne' _ hP, hm, Category.assoc, Category.assoc,
      ← G.mulMap_natCast, G.complexPoint_mulMap, Nat.cast_smul_eq_nsmul]
  obtain ⟨f, ⟨hf, he⟩, _⟩ := C.existsUnique_factor_of_torsion σ a F back tors
  refine ⟨f, ⟨hf, fun n hn P hP ↦ ?_⟩, he⟩
  rw [C.factor_eq_on_torsion σ a F back mul hf he n (Nat.pos_of_ne_zero hn) P hP]
  unfold F
  rw [act n hn P hP]

#print axioms GoodModel.hom_ext_torsion
#print axioms Acts.id
#print axioms Acts.comp
#print axioms Acts.unique
#print axioms Comparisons.exists_acts
end TorsionFields.Geometry.CMModel
