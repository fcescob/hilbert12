import Research.Geometry.CMWord

/-! Simultaneous congruences at finite torsion levels. Agreement of absolute
lifts is needed only on a single finite extension selected before the word. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New IntermediateField
open scoped Classical MonoidalCategory
set_option maxHeartbeats 850000

/-- A finite family of choices, compatible under divisibility, contains a
single choice satisfying every level. -/
theorem finite_choice_levels {A : Type*} {S : Set A} (hS : S.Finite) (P : A → ℕ → Prop)
    (down : ∀ a m n, n ≠ 0 → m ∣ n → P a n → P a m)
    (exists_level : ∀ n : ℕ, n ≠ 0 → ∃ a ∈ S, P a n) :
    ∃ a ∈ S, ∀ n : ℕ, n ≠ 0 → P a n := by
  by_contra! h
  let := hS.fintype
  choose k hk bad using fun a : S => h a.val a.property
  obtain ⟨a,ha,good⟩ := exists_level (∏ i : S, k i) (Finset.prod_ne_zero_iff.mpr fun i _ => hk i)
  let i : S := ⟨a,ha⟩
  exact bad i (down a _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => hk j)
    (Finset.dvd_prod_of_mem k (Finset.mem_univ i)) good)

lemma smul_residueAction_of_congr {E : Type} [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {x : FiniteIdeleGroup E} (hx : Integral x)
    {n : ℕ} (hn : n ≠ 0) {P : M} (hP : n • P = 0) {a b : 𝓞 E}
    (eq : residueMod x n hx hn * Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ b) :
    a • residueAction hx hn hP = b • P := by
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  rw [← hr,← map_mul,Ideal.Quotient.eq,Ideal.mem_span_singleton] at eq
  obtain ⟨t,ht⟩ := eq
  rw [residueAction_eq_smul _ _ _ hr.symm,← mul_smul,mul_comm a r,← sub_eq_zero,← sub_smul,
    ht,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,hP,smul_zero]

variable {K E : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel E L L.val.toRingHom} (C : Comparisons K G)
  {γ δ : Gal(ℂ/K)} {x : FiniteIdeleGroup E} {m n : ℕ}

namespace Comparisons

/-- Equality on the whole level, with the very same comparison used on
all levels and all choices of arithmetic word. -/
def AtLevel (γ : Gal(ℂ/K)) (hx : Integral x) (a : 𝓞 E) (n : ℕ) : Prop :=
  ∀ (hn : n ≠ 0) (P : 𝟙_ _ ⟶ G.X) (hP : n • P = 0),
    specMap γ.toRingHom ≫ (residueAction hx hn hP).left ≫ G.q.left ≫ C.back (γ.restrictNormal L) =
      (a • P).left ≫ G.q.left

variable {C} {hx : Integral x} {a : 𝓞 E}

omit [NumberField K] in
lemma AtLevel.of_dvd (h : C.AtLevel γ hx a n) (hn : n ≠ 0) (div : m ∣ n) : C.AtLevel γ hx a m := by
  intro hm P hP
  have hnP : n • P = 0 := by
    obtain ⟨c,rfl⟩ := div
    rw [mul_comm,mul_smul,hP,smul_zero]
  rw [residueAction_independent hx hm hn hP hnP]
  exact h hn P hnP

/-- At each level it suffices to approximate the given lift on the model
field and all marked torsion points of that level. -/
theorem exists_test_field (G : GoodModel E L L.val.toRingHom) (hn : n ≠ 0) :
    ∃ (D : IntermediateField K ℂ) (_ : NumberField D) (_ : IsGalois K D),
      ∀ γ δ : Gal(ℂ/K), γ.restrictNormal D = δ.restrictNormal D →
        γ.restrictNormal L = δ.restrictNormal L ∧
          ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 → specMap γ.toRingHom ≫ P.left ≫ G.q.left =
            specMap δ.toRingHom ≫ P.left ≫ G.q.left := by
  obtain ⟨T,_,_,hp⟩ := G.exists_marked_torsion_field K hn
  let D := L ⊔ T
  have : NumberField D := NumberField.of_module_finite K _
  have : IsGalois K D := {}
  refine ⟨D,inferInstance,inferInstance,fun γ δ e => ?_⟩
  have eq (z : ℂ) (hz : z ∈ D) : γ z = δ z := by
    let d : D := ⟨z,hz⟩
    exact (AlgEquiv.restrictNormal_apply D γ d).symm.trans
      ((congrArg (fun σ : Gal(D/K) => (σ d : ℂ)) e).trans (AlgEquiv.restrictNormal_apply D δ d))
  refine ⟨AlgEquiv.ext fun z => Subtype.ext ?_,fun P hP => ?_⟩
  · rw [AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply]
    exact eq _ ((show L ≤ D from le_sup_left) z.property)
  · obtain ⟨Q,hQ⟩ := hp P hP
    have he : γ.toRingHom.comp T.val.toRingHom = δ.toRingHom.comp T.val.toRingHom :=
      RingHom.ext fun z => eq _ ((show T ≤ D from le_sup_right) z.property)
    rw [← hQ,← Category.assoc,ModelDescent.spMap_comp_eq he,← Category.assoc,
      ModelDescent.spMap_comp_eq (g := δ.toRingHom) (f := T.val.toRingHom) rfl]

/-- Change from the word idèle to the desired integral idèle. The word is
trivial on the level, as is the approximation error, but `x` need not be. -/
theorem Word.atLevel {y z : FiniteIdeleGroup E} {u : Eˣ}
    (w : C.Word δ m y) (hx : Integral x) (hn : n ≠ 0) (cop : n.Coprime m)
    (hbase : δ.restrictNormal L = γ.restrictNormal L)
    (hδ : ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 → specMap δ.toRingHom ≫ P.left ≫ G.q.left =
        specMap γ.toRingHom ≫ P.left ≫ G.q.left)
    (hu : Balanced u) (hz : z ∈ FiniteIdeleGroup.integralSubgroup)
    (he : y * (IdeleGroup.principalIdele E u).2 = x * z)
    (hy : Integral y) (hyn : residueMod y n hy hn = 1)
    (hzn : residueMod z n (.of_mem_integralSubgroup hz) hn = 1) :
    ∃ (b : 𝓞 E) (hb : b ≠ 0),
      Certificate (Fintype.card Gal(L/K)) (C.returnFactor (γ.restrictNormal L)) x (toUnit b hb) ∧
        C.AtLevel γ hx b n := by
  obtain ⟨_,r,hr,cert,action⟩ := w
  have cert' := cert.change hu he hz
  rw [hbase] at cert'
  obtain ⟨b,hb,hb'⟩ := cert'.exists_toUnit Fintype.card_pos hx
  have hc := residueMod_change hr hb hb' he hy hx (.of_mem_integralSubgroup hz) hn hyn hzn
  refine ⟨b,hb,by rw [hb']; exact cert',fun hn P hP => ?_⟩
  let Q := residueAction hx hn hP
  have kill : n • Q = 0 := residueAction_killed hx hn hP
  have act := action n hn cop Q kill
  rw [hbase,← Category.assoc Q.left,← Category.assoc,hδ Q kill,
    show r • Q = b • P from smul_residueAction_of_congr hx hn hP hc] at act
  simpa only [Category.assoc] using act

end Comparisons
#print axioms finite_choice_levels
#print axioms Comparisons.exists_test_field
#print axioms Comparisons.Word.atLevel
end TorsionFields.Geometry.CMModel
