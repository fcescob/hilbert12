import Research.Geometry.CMComparisons
import Research.Geometry.CMSpreadPair
import Universal.Automorphisms

/-! Simultaneous integral isogeny pairs for all conjugates of a marked CM model. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.ModelDescent
set_option maxHeartbeats 1500000

/-- The coefficient fields are not given as extensions of `K`. Form their
compositum with the image of `K` over `ℚ` before taking the normal closure over `K`. -/
private theorem common_galois_field (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {I : Type} [Finite I] {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (τ : ∀ i, F i →+* ℂ) :
    ∃ (T : IntermediateField K ℂ) (_ : NumberField T) (_ : IsGalois K T)
      (u : ∀ i, F i →+* T), ∀ i, T.val.toRingHom.comp (u i) = τ i := by
  let P := (algebraMap K ℂ).toRatAlgHom.fieldRange
  let R (i : I) := (τ i).toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ P := (algebraMap K ℂ).toRatAlgHom.toLinearMap.finiteDimensional_range
  have : ∀ i, FiniteDimensional ℚ (R i) := fun i ↦ (τ i).toRatAlgHom.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ (⨆ i, R i : IntermediateField ℚ ℂ) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  let M := P ⊔ ⨆ i, R i
  have hK (x : K) : algebraMap K ℂ x ∈ M := (le_sup_left : P ≤ M) ⟨x, rfl⟩
  let U : IntermediateField K ℂ := M.toSubfield.toIntermediateField hK
  have : FiniteDimensional ℚ U := inferInstanceAs (FiniteDimensional ℚ M)
  have : FiniteDimensional K U := Module.Finite.right ℚ K U
  let T := IntermediateField.normalClosure K U ℂ
  have hn : IsNormalClosure K U T :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ ↦ IsAlgClosed.splits _)
  have : Normal K T := hn.normal
  have mem (i : I) (x : F i) : τ i x ∈ T :=
    U.le_normalClosure ((show R i ≤ M from le_sup_of_le_right (le_iSup R i)) ⟨x, rfl⟩)
  exact ⟨T, NumberField.of_module_finite K T, ⟨⟩, fun i ↦ (τ i).codRestrict T (mem i), fun _ ↦ rfl⟩

variable {E K L : Type} [Field E] [CMType E] [Field K] [Algebra K ℂ]
  [Field L] [NumberField L] {η : L →+* ℂ} (G : GoodModel E L η)

/-- Only the restriction `θ` of a complex conjugation to the original coefficient
field occurs in the integral conclusion. -/
private theorem GoodModel.pair_for_embedding
    (hΦ : ∀ σ : Gal(ℂ/K), ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w))
    {θ : L →+* ℂ} (hθ : ∃ σ : Gal(ℂ/K), σ.toRingHom.comp η = θ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F →+* ℂ) (a b : L →+* F),
      τ.comp a = η ∧ τ.comp b = θ ∧ ∃ m : ℕ, 0 < m ∧ HasLinearPair (𝓞 E) m
        ((Over.pullback (specMap (RingOfIntegers.mapRingHom a))).obj G.A)
        ((Over.pullback (specMap (RingOfIntegers.mapRingHom b))).obj G.A) := by
  obtain ⟨σ, rfl⟩ := hθ
  obtain ⟨m, f, g, hm, _, _, fg, gf, -⟩ := exists_conjugate_isogenies G.u G.emb G.par
    G.action G.I G.lattice σ.toRingEquiv (hΦ σ)
  obtain ⟨_, hc, -⟩ := compose_linear_base_changes (d := complexPoint (σ.toRingHom.comp η))
    (spMap_comp_eq (g := σ.toRingHom) (f := η.comp (algebraMap (𝓞 L) L)) rfl)
    (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := G.X) (specMap σ.toRingHom)) G.cartesian
  obtain ⟨F, _, _, τ, a, b, ha, hb, pair⟩ := exists_integral_linear_pair G.cartesian hc g f gf fg
  exact ⟨F, inferInstance, inferInstance, τ, a, b, ha, hb, m, hm, pair⟩

/-- The source is the prescribed extension of `G`. The target is its iterated
pullback, first along `j` and then along `σ`, not just an isomorphic model. -/
private theorem GoodModel.transport_pair {F : Type} [Field F] [NumberField F]
    {T : IntermediateField K ℂ} [NumberField T] {j : L →+* T} (e : T.val.toRingHom.comp j = η)
    (σ : Gal(T/K)) {a b : L →+* F} (u : F →+* T)
    (ha : u.comp a = j) (hb : u.comp b = σ.toRingHom.comp j) {m : ℕ}
    (pair : HasLinearPair (𝓞 E) m
      ((Over.pullback (specMap (RingOfIntegers.mapRingHom a))).obj G.A)
      ((Over.pullback (specMap (RingOfIntegers.mapRingHom b))).obj G.A)) :
    HasLinearPair (𝓞 E) m (G.extend j e).A ((Over.pullback (baseAut σ)).obj (G.extend j e).A) := by
  have ea : (RingOfIntegers.mapRingHom u).comp (RingOfIntegers.mapRingHom a) =
      RingOfIntegers.mapRingHom j := RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun ha x.val)
  have eb : (RingOfIntegers.mapRingHom u).comp (RingOfIntegers.mapRingHom b) =
      RingOfIntegers.mapRingHom (σ.toRingHom.comp j) :=
    RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun hb x.val)
  have hj := Variety.isGroupBaseChange_counit (A := G.A) (O := 𝓞 E)
    (specMap (RingOfIntegers.mapRingHom j))
  obtain ⟨_, hp, -⟩ := factor_linear_base_change _ _ (spMap_comp_eq ea) hj
  obtain ⟨_, hc, -⟩ := compose_linear_base_changes
    (d := specMap (RingOfIntegers.mapRingHom (σ.toRingHom.comp j))) (spMap_comp_eq rfl)
    (Variety.isGroupBaseChange_counit (A := (G.extend j e).A) (O := 𝓞 E) (baseAut σ)) hj
  obtain ⟨_, hq, -⟩ := factor_linear_base_change _ _ (spMap_comp_eq eb) hc
  exact pair.baseChange hp hq

/-- One finite Galois extension works for every conjugate. Enlarging the common
field introduces no new restrictions to `L`: each automorphism lifts to `ℂ/K`. -/
theorem GoodModel.exists_common_pair [NumberField K]
    (hΦ : ∀ σ : Gal(ℂ/K), ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w)) :
    ∃ (T : IntermediateField K ℂ) (_ : NumberField T) (_ : IsGalois K T)
      (j : L →+* T) (e : T.val.toRingHom.comp j = η), ∀ σ : Gal(T/K),
      ∃ m : ℕ, 0 < m ∧ HasLinearPair (𝓞 E) m (G.extend j e).A
        ((Over.pullback (baseAut σ)).obj (G.extend j e).A) := by
  let I := Set.range fun γ : Gal(ℂ/K) ↦ γ.toRingHom.comp η
  choose F fld nf τ a b ha hb pairs using fun i : I ↦ G.pair_for_embedding hΦ i.property
  obtain ⟨T, _, _, u, hu⟩ := common_galois_field K τ
  have compat (i : I) (c : L →+* F i) : T.val.toRingHom.comp ((u i).comp c) = (τ i).comp c :=
    congrArg (fun r : F i →+* ℂ ↦ r.comp c) (hu i)
  let i₀ : I := ⟨η, 1, rfl⟩
  let j := (u i₀).comp (a i₀)
  have e : T.val.toRingHom.comp j = η := (compat i₀ _).trans (ha i₀)
  refine ⟨T, inferInstance, inferInstance, j, e, fun σ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_complex_lift σ
  let i : I := ⟨T.val.toRingHom.comp (σ.toRingHom.comp j), γ, RingHom.ext fun x ↦
    (congrArg γ (RingHom.congr_fun e x).symm).trans (hγ (j x))⟩
  have cancel {v w : L →+* T} (h : T.val.toRingHom.comp v = T.val.toRingHom.comp w) : v = w :=
    RingHom.ext fun x ↦ T.val.injective (RingHom.congr_fun h x)
  obtain ⟨m, hm, pair⟩ := pairs i
  exact ⟨m, hm, G.transport_pair e σ (u i) (cancel (((compat i _).trans (ha i)).trans e.symm))
    (cancel ((compat i _).trans (hb i))) pair⟩

#print axioms GoodModel.exists_common_pair
end TorsionFields.Geometry.CMModel
