import Research.Geometry.CMComparisons
import Research.Geometry.CMReduction

/-! Read a comparison with Frobenius on the marked geometric fibre back on
complex division points. The Frobenius congruence is needed only on the field
of definition of the point, not on the ambient algebraically closed field. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
set_option maxHeartbeats 900000

variable {L : Type} [Field L] [NumberField L]

section Valuations
variable {D T : Type} [Field D] [Field T]

/-- The restriction of `γ` to the embedded field `ι(D)` induces the `p`-power
map modulo `V`. The strict inequality expresses membership in the maximal
ideal as a subset of the ambient field, without requiring `γ(V) = V`. -/
def IsFrobeniusOn (V : ValuationSubring T) (p : ℕ) (ι : D →+* T) (γ : T →+* T) : Prop :=
  ∀ a : D, ι a ∈ V → V.valuation (γ (ι a) - ι a ^ p) < 1

theorem isFrobeniusOn_iff (V : ValuationSubring T) (p : ℕ) (ι : D →+* T) (γ : T →+* T) :
    IsFrobeniusOn V p ι γ ↔
      ∀ a : D, ι a ∈ V → γ (ι a) - ι a ^ p ∈ V.subtype '' (maximalIdeal V : Set V) := by
  constructor
  · intro h a ha
    let z : V := ⟨_, (V.valuation_le_one_iff _).mp (h a ha).le⟩
    exact ⟨z, (V.valuation_lt_one_iff z).mpr (h a ha), rfl⟩
  · intro h a ha
    obtain ⟨z, hz, e⟩ := h a ha
    rw [← e]
    exact (V.valuation_lt_one_iff z).mp hz

/-- The base of the point need not be specified in advance: each element
of the number ring is integral in the valuation ring of its field of definition. -/
private theorem exists_integral_point {Z : Scheme} (s : Z ⟶ Spec (.of (𝓞 L))) [IsProper s]
    (W : ValuationSubring D) (P : Spec (.of D) ⟶ Z) :
    ∃ z : Spec (.of W) ⟶ Z, specMap W.subtype ≫ z = P := by
  let b := (Spec.preimage (P ≫ s)).hom
  have mem (a : 𝓞 L) : b a ∈ W := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W) (K := D)
      (((IsIntegral.of_finite ℤ a).map b.toIntAlgHom).tower_top (A := W))
    exact hy ▸ y.property
  let sq : ValuativeCommSq s := {
    R := W, K := D, i₁ := P, i₂ := specMap (b.codRestrict W.toSubring mem)
    commSq := ⟨by rw [← Spec.map_comp]; exact (Spec.map_preimage _).symm⟩ }
  have ex := (UniversallyClosed.eq_valuativeCriterion.le _ _ s inferInstance).1
  obtain ⟨⟨z, hz, -⟩⟩ : sq.commSq.HasLift := ex sq
  exact ⟨z, hz⟩

/-- First extend the point over `D ∩ V`. Both embeddings of this valuation
ring into `V` then give integral points, with the prescribed residue relation. -/
theorem IsFrobeniusOn.exists_integral_points {V : ValuationSubring T} {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField V) p] {ι : D →+* T} {γ : T →+* T}
    (h : IsFrobeniusOn V p ι γ) {Z : Scheme} (s : Z ⟶ Spec (.of (𝓞 L))) [IsProper s]
    (P : Spec (.of D) ⟶ Z) :
    ∃ u v : Spec (.of V) ⟶ Z,
      specMap V.subtype ≫ u = specMap ι ≫ P ∧
      specMap V.subtype ≫ v = specMap γ ≫ specMap ι ≫ P ∧
      specMap (residue V) ≫ v =
        specMap (frobPow (CharP.cast_eq_zero (ResidueField V) p) 1) ≫ specMap (residue V) ≫ u := by
  let W := V.comap ι
  obtain ⟨z, hz⟩ := exists_integral_point s W P
  let f : W →+* V := (ι.comp W.subtype).codRestrict V.toSubring fun a ↦ a.property
  have mem (a : W) : γ (ι a) ∈ V := by
    have hd := (V.valuation_le_one_iff _).mp (h a a.property).le
    rw [← sub_add_cancel (γ (ι a)) (ι a ^ p)]
    exact V.add_mem _ _ hd (pow_mem (show ι a ∈ V from a.property) p)
  let g : W →+* V := (γ.comp (ι.comp W.subtype)).codRestrict V.toSubring mem
  let F := frobPow (CharP.cast_eq_zero (ResidueField V) p) 1
  have residue_eq : (residue V).comp g = F.comp ((residue V).comp f) := by
    apply RingHom.ext
    intro a
    change residue V (g a) = residue V (f a) ^ (p ^ 1)
    rw [pow_one, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]
    exact h a a.property
  refine ⟨specMap f ≫ z, specMap g ≫ z, ?_, ?_, ?_⟩
  · rw [← hz, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  · rw [← hz, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  · have eq : specMap (residue V) ≫ specMap g = specMap F ≫ specMap (residue V) ≫ specMap f := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext residue_eq)
    rw [← Category.assoc, eq, Category.assoc, Category.assoc]

end Valuations

variable {E : Type} [Field E] [CMType E] {η : L →+* ℂ}
  (G : GoodModel E L η) (V : ValuationSubring ℂ)
local notation "κ" => ResidueField V

/-- A linear reduction map to *any* marked special fibre, with its equation
for every integral extension of the point and injectivity at unit levels. -/
theorem GoodModel.exists_specialization_map
    {Y : Over (Spec (.of κ))} [AddObj Y] [ModuleObj (𝓞 E) Y]
    {q : (Over.map (specMap ((residue V).comp (integerEmbedding V η)))).obj Y ⟶ G.A}
    (hq : IsGroupBaseChange (R := 𝓞 E) _ q) :
    ∃ r : (𝟙_ _ ⟶ G.X) →ₗ[𝓞 E] (𝟙_ _ ⟶ Y),
      (∀ (x : 𝟙_ _ ⟶ G.X) (u : Spec (.of V) ⟶ G.A.left),
        specMap V.subtype ≫ u = x.left ≫ G.q.left → (r x).left ≫ q.left = specMap (residue V) ≫ u) ∧
      ∀ {n : ℕ}, IsUnit (n : V) → ∀ x y, n • x = 0 → n • y = 0 →
        (r x).left ≫ q.left = (r y).left ≫ q.left → x = y := by
  obtain ⟨π, hX, facX⟩ := G.generic_over_valuation V
  obtain ⟨ρ, hY, facY⟩ := ModelDescent.factor_linear_base_change
    (specMap (residue V)) (specMap (integerEmbedding V η)) (ModelDescent.spMap_comp_eq rfl) hq
  let r := specializePoint hX hY
  refine ⟨r, fun x u hu ↦ ?_, fun {n} hn x y hx hy he ↦ ?_⟩
  · let z := (genericSectionEquiv hX).symm x
    let b := Limits.pullback.fst G.A.hom (specMap (integerEmbedding V η))
    have : IsDominant (specMap V.subtype) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
    have : IsReduced (𝟙_ (Over (Spec (.of V)))).left :=
      inferInstanceAs (IsReduced (Spec (.of V)))
    have generic : specMap V.subtype ≫ z.left ≫ b = specMap V.subtype ≫ u := by
      rw [← Category.assoc, genericSectionEquiv_symm_comp, Category.assoc, facX, hu]
    have same : z.left ≫ b = u := ext_of_isDominant_of_isSeparated G.A.hom
      (ext_of_isDominant (specMap V.subtype) (by simpa only [← Category.assoc] using generic =≫ G.A.hom))
      (specMap V.subtype) generic
    rw [← facY, ← Category.assoc, specializePoint_comp, Category.assoc, same]
  · have eq : r x = r y := hq.pointEquiv.injective (Over.OverMorphism.ext he)
    apply sub_eq_zero.mp
    apply specializePoint_eq_zero_of_nsmul hX hY hn
    · rw [smul_sub, hx, hy, sub_self]
    · rw [map_sub, sub_eq_zero]; exact eq

/-- Equality of the underlying special test points detects equality at every
unit level of the original complex model. No markings of the special fibre
or assumptions on the fields of definition of the points are needed. -/
theorem GoodModel.torsion_eq_of_reduction_eq {n : ℕ} (hn : IsUnit (n : V))
    {x y : 𝟙_ _ ⟶ G.X} (hx : n • x = 0) (hy : n • y = 0)
    {u v : Spec (.of V) ⟶ G.A.left} (hu : specMap V.subtype ≫ u = x.left ≫ G.q.left)
    (hv : specMap V.subtype ≫ v = y.left ≫ G.q.left)
    (he : specMap (residue V) ≫ u = specMap (residue V) ≫ v) : x = y := by
  have hi := isGroupBaseChange_counit (A := G.A) (O := 𝓞 E) (specMap (integerEmbedding V η))
  have hs := isGroupBaseChange_counit (A := G.integral V) (O := 𝓞 E) (specMap (residue V))
  obtain ⟨q, hq, -⟩ := ModelDescent.compose_linear_base_changes
    (d := specMap ((residue V).comp (integerEmbedding V η))) (ModelDescent.spMap_comp_eq rfl) hs hi
  obtain ⟨r, hr, inj⟩ := G.exists_specialization_map V hq
  exact inj hn x y hx hy (by rw [hr x u hu, hr y v hv, he])

namespace Comparisons
variable {G V} {K : Type} [Field K] [Algebra K L] [Algebra K ℂ]
  (C : Comparisons K G) (σ : Gal(L/K)) (γ : Gal(ℂ/K))

/-- The comparison returns the conjugated point to the marked complex fibre
and preserves every division relation. -/
theorem exists_conjugate_torsion (compat : γ.toRingHom.comp η = η.comp σ.toRingHom)
    {n : ℕ} (x : 𝟙_ _ ⟶ G.X) (hx : n • x = 0) :
    ∃ y : 𝟙_ _ ⟶ G.X, n • y = 0 ∧
      y.left ≫ G.q.left = specMap γ.toRingHom ≫ (x.left ≫ G.q.left) ≫ C.back σ := by
  let t := specMap γ.toRingHom
  have e : t ≫ complexPoint η = complexPoint η ≫ baseAut σ := by
    rw [complexPoint_baseAut]
    exact ModelDescent.spMap_comp_eq (RingHom.ext fun a ↦ DFunLike.congr_fun compat (a : L))
  have base : t ≫ complexPoint η ≫ baseAut σ⁻¹ = complexPoint η := by
    rw [← Category.assoc, e, Category.assoc, ← baseAut_mul, mul_inv_cancel, baseAut_one, Category.comp_id]
  let H := (RelativeLinear.of_baseChange G.cartesian).comp (C.back_linear σ)
  let j : (Over.map (complexPoint η)).obj (𝟙_ _) ⟶ Over.mk (t ≫ complexPoint η ≫ baseAut σ⁻¹) :=
    Over.homMk (𝟙 _) (by simp [base])
  let z := j ≫ H.onPoints t (toUnit (Over.mk t) ≫ x)
  refine ⟨G.cartesian.pointEquiv.symm z, ?_, ?_⟩
  · dsimp only [z]
    rw [← map_nsmul, ← AddMonObj.comp_nsmul, ← map_nsmul, ← AddMonObj.comp_nsmul,
      hx, AddMonObj.comp_zero, map_zero, AddMonObj.comp_zero, map_zero]
  · have eq := congrArg CommaMorphism.left (G.cartesian.pointEquiv.apply_symm_apply z)
    change (G.cartesian.pointEquiv.symm z).left ≫ G.q.left =
      𝟙 _ ≫ (t ≫ x.left) ≫ G.q.left ≫ C.back σ at eq
    rw [Category.id_comp, Category.assoc, ← Category.assoc x.left] at eq
    exact eq

/-- Test the special Frobenius equation on a division point defined over `D`.
The comparison is over `σ⁻¹`, so the resulting equality is on the original
complex fibre. No stability of the ambient valuation under `γ` is used. -/
theorem compare_torsion_of_special_frobenius
    (compat : γ.toRingHom.comp η = η.comp σ.toRingHom)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p]
    {Y : Over (Spec (.of κ))} [AddObj Y] [ModuleObj (𝓞 E) Y]
    {q : (Over.map (specMap ((residue V).comp (integerEmbedding V η)))).obj Y ⟶ G.A}
    (hq : IsGroupBaseChange (R := 𝓞 E) _ q) {a : 𝓞 E}
    (frob : absFrobenius (l := p) 1 Y ≫ q.left ≫ C.back σ = (a • 𝟙 Y).left ≫ q.left)
    {n : ℕ} (hn : n.Coprime p) (x : 𝟙_ _ ⟶ G.X) (hx : n • x = 0)
    {D : Type} [Field D] (ι : D →+* ℂ) (P : Spec (.of D) ⟶ G.A.left)
    (hP : specMap ι ≫ P = x.left ≫ G.q.left) (hγ : IsFrobeniusOn V p ι γ.toRingHom) :
    specMap γ.toRingHom ≫ (x.left ≫ G.q.left) ≫ C.back σ = (a • x).left ≫ G.q.left := by
  obtain ⟨r, hr, inj⟩ := G.exists_specialization_map V hq
  obtain ⟨u, v, hu, hv, he⟩ := hγ.exists_integral_points G.A.hom P
  rw [hP] at hu hv
  obtain ⟨y, hy, gy⟩ := C.exists_conjugate_torsion σ γ compat x hx
  have lift : specMap V.subtype ≫ v ≫ C.back σ = y.left ≫ G.q.left := by
    rw [← Category.assoc, hv, Category.assoc, gy]
  have ha : n • (a • x) = 0 := by rw [smul_comm, hx, smul_zero]
  have red : (r y).left ≫ q.left = (r (a • x)).left ≫ q.left := by
    have act : r (a • x) = r x ≫ (a • 𝟙 Y) := by rw [map_smul, ModuleObj.comp_smul, Category.comp_id]
    have hf := comp_absFrobenius (l := p) 1 Y (B := .of κ) (r x).left
    rw [hr y _ lift, ← Category.assoc, he, ← hr x u hu, act, Over.comp_left,
      Category.assoc (r x).left, ← frob, ← Category.assoc (r x).left, hf]
    simp only [Category.assoc]
  have eq := inj (isUnit_of_coprime_residueChar hn) y (a • x) hy ha red
  rw [← gy, eq]

#print axioms IsFrobeniusOn.exists_integral_points
#print axioms GoodModel.torsion_eq_of_reduction_eq
#print axioms exists_conjugate_torsion
#print axioms compare_torsion_of_special_frobenius
end Comparisons
end TorsionFields.Geometry.CMModel
