import Research.Geometry.CMCommonPair

/-! Untwisting a finite system of conjugate isogenies. All comparisons are
morphisms of the original integral scheme, even at ramified primes. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical
set_option maxHeartbeats 900000

variable {S T : Scheme.{0}} {R : Type} [Ring R]
  {A : Over S} {B : Over T} [AddObj A] [AddObj B] [ModuleObj R A] [ModuleObj R B]
  {s : S ⟶ T} {f : A.left ⟶ B.left}

lemma RelativeLinear.inverse (h : RelativeLinear R A B s f) [IsIso f] (t : T ⟶ S)
    (hs : s ≫ t = 𝟙 _) (ht : t ≫ s = 𝟙 _) : RelativeLinear R B A t (inv f) := by
  have hw : inv f ≫ A.hom = B.hom ≫ t := by
    rw [← cancel_epi f,IsIso.hom_inv_id_assoc,← Category.assoc,h.over,Category.assoc,hs,
      Category.comp_id]
  refine ⟨hw,fun {X} => ?_⟩
  let U := (Over.map t).obj X
  let j : (Over.map s).obj U ⟶ X := Over.homMk (𝟙 _) (by simp [U,ht])
  let H : (U ⟶ A) →ₗ[R] ((Over.map s).obj U ⟶ B) := h.linear.mk'
  let G (x : X ⟶ B) : U ⟶ A := (Over.map t).map x ≫ Over.homMk (inv f) hw
  have hi : Function.Injective H := by
    intro x y he
    exact Over.OverMorphism.ext ((cancel_mono f).mp (congrArg CommaMorphism.left he))
  have he (x : X ⟶ B) : H (G x) = j ≫ x := by
    apply Over.OverMorphism.ext
    change (x.left ≫ inv f) ≫ f = 𝟙 _ ≫ x.left
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]
  change IsLinearMap R G
  exact ⟨fun x y => hi (by rw [map_add,he,he,he,comp_add]),
    fun a x => hi (by rw [map_smul,he,he,ModuleObj.comp_smul])⟩

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
  {E : Type} [Field E] [CMType E] {η : L →+* ℂ}

omit [NumberField L] in
instance baseAut_isIso (σ : Gal(L/K)) : IsIso (baseAut σ) :=
  ⟨⟨baseAut σ⁻¹,by rw [← baseAut_mul,mul_inv_cancel,baseAut_one],
    by rw [← baseAut_mul,inv_mul_cancel,baseAut_one]⟩⟩

omit [NumberField L] in
lemma untwist_pair {A : Over (Base L)} [AddObj A] [ModuleObj R A] (σ : Gal(L/K))
    {m : ℕ} (h : HasLinearPair R m A ((Over.pullback (baseAut σ)).obj A)) :
    ∃ b d : A.left ⟶ A.left, RelativeLinear R A A (baseAut σ⁻¹) b ∧
      RelativeLinear R A A (baseAut σ) d ∧ b ≫ d = (m • 𝟙 A).left ∧ d ≫ b = (m • 𝟙 A).left := by
  obtain ⟨f,g,_,_,fg,gf⟩ := h
  let p : (Over.map (baseAut σ)).obj ((Over.pullback (baseAut σ)).obj A) ⟶ A :=
    (Over.mapPullbackAdj (baseAut σ)).counit.app A
  have hq : IsGroupBaseChange (R := R) (baseAut σ) p := Variety.isGroupBaseChange_counit _
  have : IsIso p.left := hq.isPullback.isIso_fst_of_isIso
  have h := RelativeLinear.of_baseChange hq
  have i := h.inverse (baseAut σ⁻¹) (by rw [← baseAut_mul,mul_inv_cancel,baseAut_one])
    (by rw [← baseAut_mul,inv_mul_cancel,baseAut_one])
  refine ⟨inv p.left ≫ g.left,f.left ≫ p.left,?_,?_,?_,?_⟩
  · simpa only [Category.comp_id] using i.comp (RelativeLinear.of_linear R g)
  · simpa only [Category.id_comp] using (RelativeLinear.of_linear R f).comp h
  · rw [Category.assoc,← Category.assoc g.left,← Over.comp_left,gf,hq.nsmul_id_comp,
      IsIso.inv_hom_id_assoc]
  · rw [Category.assoc,IsIso.hom_inv_id_assoc,← Over.comp_left,fg]

lemma comparisons_of_pairs {G : GoodModel E L η}
    (pairs : ∀ σ : Gal(L/K), ∃ m : ℕ, 0 < m ∧ HasLinearPair (𝓞 E) m G.A
      ((Over.pullback (baseAut σ)).obj G.A)) : Nonempty (Comparisons K G) := by
  choose m hm h using pairs
  choose b d hb hd bd db using fun σ => untwist_pair σ (h σ)
  exact ⟨⟨b,d,m,hm,hb,hd,bd,db⟩⟩

/-- No Galois descent of a prescribed analytic map is necessary. Specialize
any finite list of compatible pairs, then untwist the projections. -/
theorem exists_comparisons (K E : Type) [Field K] [NumberField K] [Algebra K ℂ] [Field E]
    [CMType E] (hΦ : ∀ σ : Gal(ℂ/K), ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w)) :
    ∃ (T : IntermediateField K ℂ) (_ : NumberField T) (_ : IsGalois K T)
      (G : GoodModel E T T.val.toRingHom), G.HasGenericLine ∧ Nonempty (Comparisons K G) := by
  obtain ⟨L,_,_,η,⟨G⟩⟩ := exists_good_model E
  obtain ⟨L',_,_,u,τ,hu,line⟩ := G.exists_generic_line_extension
  obtain ⟨T,_,_,j,e,pairs⟩ := (G.extend u hu).exists_common_pair hΦ
  exact ⟨T,inferInstance,inferInstance,_,line.extend j e,comparisons_of_pairs pairs⟩

#print axioms RelativeLinear.inverse
#print axioms untwist_pair
#print axioms exists_comparisons
end TorsionFields.Geometry.CMModel
