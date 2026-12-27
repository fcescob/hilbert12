import Research.Geometry.CMGoodModel
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.Shimura.AbelianScheme.CMIsogenyKernelComparison
import Lib.Shimura.AbelianScheme.CMSeparableIsogeny

/-! Dividing integral homomorphisms by testing one marked complex fibre. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety
set_option maxHeartbeats 2000000

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  {η : L →+* ℂ}
  {A B : Over (Spec (.of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
  [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
  {X Y : Over (Spec (.of ℂ))} [AddObj X] [AddObj Y]
  [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
  {p : (Over.map (complexPoint η)).obj X ⟶ A}
  {q : (Over.map (complexPoint η)).obj Y ⟶ B}

private theorem complexPoint_dominant (η : L →+* ℂ) :
    IsSchemeTheoreticallyDominant (complexPoint η) :=
  ModelDescent.isSchemeTheoreticallyDominant_specMap _
    (η.injective.comp (IsFractionRing.injective (𝓞 L) L))

private theorem linear_scalar {R : Type} [CommRing R] {S : Scheme} (G : Over S)
    [AddObj G] [ModuleObj R G] (r : R) : IsLinear (R := R) (r • 𝟙 G) :=
  ⟨fun a ↦ by rw [ModuleObj.comp_smul, Category.comp_id, smul_comm]⟩

/-- The integral kernel is finite flat, so vanishing on its whole complex fibre
implies vanishing on the kernel scheme, even at primes dividing the denominator. -/
private theorem scalar_factor_of_complex_fibre (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {r : 𝓞 E} (hr : r ≠ 0) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f]
    (kill : ∀ {T : Over (Spec (.of ℂ))} (x : T ⟶ X), r • x = 0 → hp.pointEquiv x ≫ f = 0) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ r • g = f := by
  have := isIsogeny_globalOrderScalar A r hr
  have := linear_scalar A r
  obtain ⟨S, ι, ker⟩ := exists_finite_kernel_ring (f := r • 𝟙 A) inferInstance
  have : Flat (specOver (𝓞 L) S).hom :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ker.flat)
  have := complexPoint_dominant η
  have hi : r • ι = 0 := by
    simpa only [ModuleObj.comp_smul, Category.comp_id] using ker.comp_eq_zero
  have vanish : ι ≫ f = 0 := by
    apply ModelDescent.over_ext (complexPoint η)
    rw [← Category.assoc, AddMonObj.comp_zero]
    obtain ⟨x, hx⟩ := hp.pointEquiv.surjective
      ((Over.mapPullbackAdj (complexPoint η)).counit.app (specOver (𝓞 L) S) ≫ ι)
    rw [← hx]
    apply kill
    apply hp.pointEquiv.injective
    rw [map_smul, hx, map_zero, ← ModuleObj.comp_smul, hi, AddMonObj.comp_zero]
  obtain ⟨g, ⟨hg, eq⟩, uniq⟩ := existsUnique_linear_factor_of_isogeny (O := 𝓞 E)
    (r • 𝟙 A) f (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := ker.exists_comp_eq x hx
      rw [Category.assoc, vanish, AddMonObj.comp_zero])
  refine ⟨g, ⟨hg, (IsLinear.smul_id_comp r (f := g)).symm.trans eq⟩, fun h ⟨hh, e⟩ ↦ ?_⟩
  exact uniq h ⟨hh, (IsLinear.smul_id_comp r (f := h)).trans e⟩

/-- A nonzero order scalar divides a linear map if the map kills its complex
kernel points at one embedding. The marking need only be a group base change. -/
theorem existsUnique_linear_factor_of_complex_scalar_kernel
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {r : 𝓞 E} (hr : r ≠ 0) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f]
    (kill : ∀ x : ComplexPoint X, r • x = 0 → hp.pointEquiv x ≫ f = 0) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ r • g = f := by
  let G := (Over.pullback (complexPoint η)).obj A
  have hG := isGroupBaseChange_counit (A := A) (O := 𝓞 E) (complexPoint η)
  have hB := isGroupBaseChange_counit (A := B) (O := 𝓞 E) (complexPoint η)
  obtain ⟨u, hu, lu, _⟩ := hG.exists_hom_baseChange hB (𝟙 _) f
  have := isIsogeny_globalOrderScalar G r hr
  have := linear_scalar G r
  have : Etale (r • 𝟙 G).left := by
    let n := (Ideal.span {r}).absNorm
    have hn : n ≠ 0 := by simpa [n]
    obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, a * r = n :=
      Ideal.mem_span_singleton'.mp (Ideal.span {r}).absNorm_mem
    exact etale_of_comp_eq_nsmul _ (a • 𝟙 G) (Nat.cast_ne_zero.mpr hn)
      (by rw [ModuleObj.comp_smul, Category.comp_id, ← mul_smul, ha, Nat.cast_smul_eq_nsmul])
  obtain ⟨d, _, hd⟩ := linear_descent_of_complex_kernel (O := 𝓞 E) (r • 𝟙 G) u (fun x hx ↦ by
    rw [ModuleObj.comp_smul, Category.comp_id] at hx
    obtain ⟨z, hz⟩ := hp.pointEquiv.surjective (hG.pointEquiv x)
    have hz0 : r • z = 0 := by
      apply hp.pointEquiv.injective
      rw [map_smul, hz, ← map_smul, hx, map_zero, map_zero]
    apply hB.pointEquiv.injective
    rw [hu, NatTrans.id_app, Category.id_comp, ← hz, kill z hz0, map_zero])
  apply scalar_factor_of_complex_fibre hG hr f
  intro T x hx
  have eq := hu x
  rw [NatTrans.id_app, Category.id_comp, ← hd, ← Category.assoc,
    ModuleObj.comp_smul, Category.comp_id, hx, AddMonObj.zero_comp, map_zero] at eq
  exact eq.symm

/-- Divisibility by a positive integer can be tested on ordinary complex torsion
points; no choice of marking of the target is needed. -/
theorem existsUnique_linear_factor_of_complex_torsion (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {m : ℕ} (hm : 0 < m) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f]
    (kill : ∀ x : ComplexPoint X, m • x = 0 → hp.pointEquiv x ≫ f = 0) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ m • g = f := by
  simpa only [Nat.cast_smul_eq_nsmul] using existsUnique_linear_factor_of_complex_scalar_kernel
    hp (r := (m : 𝓞 E)) (Nat.cast_ne_zero.mpr hm.ne') f
    (fun x hx ↦ kill x (by rwa [Nat.cast_smul_eq_nsmul] at hx))

/-- The same criterion expressed with a specified map between two marked fibres. -/
theorem existsUnique_linear_factor_of_marked_complex_torsion
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p) (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    {m : ℕ} (hm : 0 < m) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f] (u : X ⟶ Y)
    (eq : p ≫ f = (Over.map (complexPoint η)).map u ≫ q)
    (kill : ∀ x : ComplexPoint X, m • x = 0 → x ≫ u = 0) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ m • g = f := by
  apply existsUnique_linear_factor_of_complex_torsion hp hm f
  intro x hx
  rw [hp.pointEquiv_apply, Category.assoc, eq, ← Category.assoc, ← Functor.map_comp,
    ← hq.pointEquiv_apply, kill x hx, map_zero]

/-- If a nonzero order multiple of a complex linear map is integral over the
original base, then the map itself extends uniquely over that same base. -/
theorem existsUnique_linear_extension_of_complex_smul
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p) (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    {r : 𝓞 E} (hr : r ≠ 0) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f]
    (t : X ⟶ Y) [IsLinear (R := 𝓞 E) t]
    (eq : p ≫ f = (Over.map (complexPoint η)).map (r • t) ≫ q) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ p ≫ g = (Over.map (complexPoint η)).map t ≫ q := by
  obtain ⟨g, ⟨hg, hgf⟩, _⟩ := scalar_factor_of_complex_fibre hp hr f (fun x hx ↦ by
    rw [hp.pointEquiv_apply, Category.assoc, eq, ← Category.assoc, ← Functor.map_comp,
      ← hq.pointEquiv_apply, ModuleObj.comp_smul, ← IsLinear.smul_comp, hx,
      AddMonObj.zero_comp, map_zero])
  have := isIsogeny_globalOrderScalar A r hr
  have cart : IsPullback (r • 𝟙 X).left p.left p.left (r • 𝟙 A).left :=
    IsPullback.of_right (by rw [Over.w, Over.w]; exact hp.isPullback.flip)
      (hp.smul_id_comp r) hp.isPullback.flip
  have : Flat (r • 𝟙 X).left := MorphismProperty.of_isPullback (P := @Flat) cart.flip inferInstance
  have : Surjective (r • 𝟙 X).left :=
    MorphismProperty.of_isPullback (P := @Surjective) cart.flip inferInstance
  let s := (Over.map (complexPoint η)).map (r • 𝟙 X)
  have : Epi s.left := Flat.epi_of_flat_of_surjective (r • 𝟙 X).left
  have : Epi s := Over.epi_of_epi_left _
  have extend : p ≫ g = (Over.map (complexPoint η)).map t ≫ q := by
    apply (cancel_epi s).mp
    have comm : s ≫ p = p ≫ (r • 𝟙 A) := Over.OverMorphism.ext (hp.smul_id_comp r)
    rw [← Category.assoc, comm, Category.assoc, IsLinear.smul_id_comp, hgf, eq]
    unfold s
    rw [← Category.assoc _ _ q, ← Functor.map_comp, IsLinear.smul_id_comp]
  have := complexPoint_dominant η
  have : IsSchemeTheoreticallyDominant p.left := .of_isPullback hp.isPullback.flip
  refine ⟨g, ⟨hg, extend⟩, fun h ⟨_, eh⟩ ↦ ?_⟩
  exact Over.OverMorphism.ext (ModelDescent.hom_ext_of_dominant B.hom (h.w.trans g.w.symm)
    p.left (congrArg CommaMorphism.left (eh.trans extend.symm)))

/-- Clearing a positive integer denominator suffices for unique integral extension. -/
theorem existsUnique_linear_extension_of_complex_nsmul
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p) (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    {m : ℕ} (hm : 0 < m) (f : A ⟶ B) [IsLinear (R := 𝓞 E) f]
    (t : X ⟶ Y) [IsLinear (R := 𝓞 E) t]
    (eq : p ≫ f = (Over.map (complexPoint η)).map (m • t) ≫ q) :
    ∃! g : A ⟶ B, IsLinear (R := 𝓞 E) g ∧ p ≫ g = (Over.map (complexPoint η)).map t ≫ q :=
  existsUnique_linear_extension_of_complex_smul hp hq (r := (m : 𝓞 E))
    (Nat.cast_ne_zero.mpr hm.ne') f t (by rwa [Nat.cast_smul_eq_nsmul])

#print axioms existsUnique_linear_factor_of_complex_scalar_kernel
#print axioms existsUnique_linear_factor_of_complex_torsion
#print axioms existsUnique_linear_factor_of_marked_complex_torsion
#print axioms existsUnique_linear_extension_of_complex_smul
#print axioms existsUnique_linear_extension_of_complex_nsmul
end TorsionFields.Geometry.CMModel
