import Research.Geometry.FiniteMorphism
import Research.Geometry.PointFiber
import Research.Geometry.StableImageComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The stable image of a proper system. We choose the ideal on the integral
model: the pullback formula for images then gives a single choice working
simultaneously over every extension of the generic field. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open StableImage

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

section Fiber
variable (F : Type) [Field F] [Algebra K F]

/-- The generic fiber over `F`; in particular `F = ℂ` gives the geometric fiber. -/
abbrev geometricFiber := pullback Y.π (genericMap K F)

/-- The given ideal action after scalar extension. -/
abbrev geometricEnd (a : Id K) : Y.geometricFiber F ⟶ Y.geometricFiber F :=
  Y.baseEnd (genericMap K F) a

lemma geometricFiber_noetherian : NoetherianSpace (Y.geometricFiber F) := by
  let t := pullback.snd Y.π (genericMap K F)
  have : IsLocallyNoetherian (Y.geometricFiber F) := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace (Y.geometricFiber F) := QuasiCompact.compactSpace_of_compactSpace t
  have : AlgebraicGeometry.IsNoetherian (Y.geometricFiber F) := {}
  exact AlgebraicGeometry.IsNoetherian.noetherianSpace

/-- Flatness lifts the generalization from an arbitrary image point to the
zero ideal of the base. -/
theorem geometricFiber_nonempty [Nonempty Y.X] : Nonempty (Y.geometricFiber F) := by
  obtain ⟨x⟩ := ‹Nonempty Y.X›
  let s : Spec (CommRingCat.of F) := (⊥ : PrimeSpectrum F)
  have hs : genericMap K F s ⤳ Y.π x := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    let i := (algebraMap K F).comp (algebraMap (𝓞 K) K)
    have hinj : Function.Injective i := (algebraMap K F).injective.comp RingOfIntegers.coe_injective
    change RingHom.ker i ≤ (Y.π x).asIdeal
    rw [(RingHom.injective_iff_ker_eq_bot i).mp hinj]
    exact bot_le
  obtain ⟨y, _, hy⟩ := Flat.generalizingMap Y.π hs
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.π) (g := genericMap K F) y s hy
  exact ⟨z⟩

/-- In particular, dimension on the complex fiber agrees with `Model.dim`,
which is defined on the fiber over `K`. -/
theorem geometricFiber_dim : topologicalKrullDim (Y.geometricFiber F) = Y.dim := by
  have h : fieldMap K F ≫ genericMap K K = genericMap K F := by
    unfold fieldMap genericMap
    rw [← Spec.map_comp]
    rfl
  let e := pullbackLeftPullbackSndIso Y.π (genericMap K K) (fieldMap K F) ≪≫
    pullback.congrHom (rfl : Y.π = Y.π) h
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans
    (dim_baseChange F (pullback.snd Y.π (genericMap K K)))

/-- The Frobenius congruences give finiteness over every extension of `K`. -/
theorem isFinite_geometricEnd [IsProper Y.π] (a : Id K) : IsFinite (Y.geometricEnd F a) := by
  unfold geometricEnd
  induction a using Id.induction with
  | one => rw [Y.baseEnd_one]; infer_instance
  | step b v ih =>
    rw [Y.baseEnd_mul]
    have := Y.isFinite_baseEnd_of_specializes v (genericMap K F) (genericMap_specializes v)
    infer_instance

end Fiber

lemma range_baseEnd {S : Scheme.{0}} (g : S ⟶ Base K) (a : Id K) :
    Set.range (Y.baseEnd g a) = pullback.fst Y.π g ⁻¹' Set.range (Y.ψ a) := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback (Y.isPullback_baseEnd g a) Set.univ

variable [IsProper Y.π]

/-- A least image exists already on the integral model. Properness makes the
images closed, and multiplication gives a lower bound for each pair. -/
theorem exists_least_range : ∃ a : Id K, ∀ b, Set.range (Y.ψ a) ⊆ Set.range (Y.ψ b) := by
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have : NoetherianSpace Y.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have hclosed (a : Id K) : IsClosed (Set.range (Y.ψ a)) := by
    have : IsProper (Y.ψ a ≫ Y.π) := by rw [Y.over]; infer_instance
    have : IsProper (Y.ψ a) := .of_comp _ Y.π
    exact (Y.ψ a).isClosedMap.isClosed_range
  let C (a : Id K) : Closeds Y.X := ⟨Set.range (Y.ψ a), hclosed a⟩
  have hm (a b : Id K) : C (a * b) ≤ C b := by
    change Set.range (Y.ψ (a * b)) ⊆ Set.range (Y.ψ b)
    rw [Y.mul]
    exact Set.range_comp_subset_range (Y.ψ a) (Y.ψ b)
  obtain ⟨_, ⟨a, rfl⟩, h⟩ := wellFounded_lt.has_min (Set.range C) (Set.range_nonempty _)
  refine ⟨a, fun b ↦ ?_⟩
  have ha : C (a * b) ≤ C a := by rw [mul_comm]; exact hm b a
  have he := ha.eq_or_lt.resolve_right (h _ (Set.mem_range_self (a * b)))
  exact he.ge.trans (hm a b)

/-- One ideal for every field extension and every orbit, independent of the point. -/
def stableIdeal : Id K := Y.exists_least_range.choose

lemma stableIdeal_least (b : Id K) : Set.range (Y.ψ Y.stableIdeal) ⊆ Set.range (Y.ψ b) :=
  Y.exists_least_range.choose_spec b

lemma stableIdeal_mul (b : Id K) :
    Set.range (Y.ψ (Y.stableIdeal * b)) = Set.range (Y.ψ Y.stableIdeal) := by
  refine Set.Subset.antisymm ?_ (Y.stableIdeal_least _)
  rw [mul_comm, Y.mul]
  exact Set.range_comp_subset_range (Y.ψ b) (Y.ψ Y.stableIdeal)

/-- All base changes of the same stable image are stable, including those
for which the generic fiber was not geometrically irreducible. -/
theorem baseEnd_stable_range {S : Scheme.{0}} (g : S ⟶ Base K) (b : Id K) :
    Y.baseEnd g b '' Set.range (Y.baseEnd g Y.stableIdeal) = Set.range (Y.baseEnd g Y.stableIdeal) := by
  rw [← Set.range_comp]
  change Set.range (Y.baseEnd g Y.stableIdeal ≫ Y.baseEnd g b) = _
  rw [← Y.baseEnd_mul, Y.range_baseEnd, Y.range_baseEnd, Y.stableIdeal_mul]

section Stable
variable (F : Type) [Field F] [Algebra K F]

/-- The stable closed subspace of the generic fiber over `F`. -/
def stableImage : Set (Y.geometricFiber F) := Set.range (Y.geometricEnd F Y.stableIdeal)

theorem stableImage_eq_iInter : Y.stableImage F = ⋂ b, Set.range (Y.geometricEnd F b) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun b ↦ ?_) (Set.iInter_subset _ Y.stableIdeal)
  unfold stableImage geometricEnd
  rw [Y.range_baseEnd, Y.range_baseEnd]
  exact Set.preimage_mono (Y.stableIdeal_least b)

theorem stableImage_closed : IsClosed (Y.stableImage F) := by
  have := Y.isFinite_geometricEnd F Y.stableIdeal
  exact (Y.geometricEnd F Y.stableIdeal).isClosedMap.isClosed_range

theorem stableImage_nonempty [Nonempty Y.X] : (Y.stableImage F).Nonempty := by
  have := Y.geometricFiber_nonempty F
  exact Set.range_nonempty _

/-- Both invariance and surjectivity, for every ideal operator. -/
theorem stableImage_image (b : Id K) :
    Y.geometricEnd F b '' Y.stableImage F = Y.stableImage F :=
  Y.baseEnd_stable_range (genericMap K F) b

theorem stableImage_dim : topologicalKrullDim (Y.stableImage F) = Y.dim := by
  have := Y.isFinite_geometricEnd F Y.stableIdeal
  exact (dim_range (Y.geometricEnd F Y.stableIdeal)).trans (Y.geometricFiber_dim F)

/-- No new components, including in lower dimensions. -/
theorem stableImage_components_subset :
    componentsIn (Y.stableImage F) ⊆ irreducibleComponents (Y.geometricFiber F) := by
  have := Y.geometricFiber_noetherian F
  have := Y.isFinite_geometricEnd F Y.stableIdeal
  exact components_range_subset (Y.geometricEnd F Y.stableIdeal) (Y.stableImage_image F _)

theorem stableImage_eq_sUnion :
    Y.stableImage F = ⋃₀ {C ∈ irreducibleComponents (Y.geometricFiber F) | C ⊆ Y.stableImage F} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.sUnion_subset fun _ h ↦ h.2)
  obtain ⟨C, hC, h⟩ := exists_component hx
  exact Set.mem_sUnion.mpr ⟨C, ⟨Y.stableImage_components_subset F hC, component_subset hC⟩, h⟩

theorem stableImage_top_component [Nonempty Y.X] :
    ∃ C ∈ componentsIn (Y.stableImage F), topologicalKrullDim C = Y.dim := by
  have := Y.geometricFiber_noetherian F
  rw [← Y.stableImage_dim F]
  exact exists_top_component (Y.stableImage_closed F) (Y.stableImage_nonempty F)

theorem stableImage_permutes (b : Id K) : Set.BijOn (Set.image (Y.geometricEnd F b))
    (componentsIn (Y.stableImage F)) (componentsIn (Y.stableImage F)) := by
  have := Y.geometricFiber_noetherian F
  have := Y.isFinite_geometricEnd F b
  exact permutes_components _ (Y.stableImage_closed F) (Y.stableImage_image F b)

/-- Take `d = Y.dim` for the top-dimensional components. -/
theorem stableImage_permutes_dim (b : Id K) (d : WithBot ℕ∞) :
    Set.BijOn (Set.image (Y.geometricEnd F b))
      {C ∈ componentsIn (Y.stableImage F) | topologicalKrullDim C = d}
      {C ∈ componentsIn (Y.stableImage F) | topologicalKrullDim C = d} := by
  have := Y.geometricFiber_noetherian F
  have := Y.isFinite_geometricEnd F b
  exact permutes_components_dim _ (Y.stableImage_closed F) (Y.stableImage_image F b) d

end Stable

section Points
variable {F : Type} [Field F] [Algebra K F]

/-- An `F`-valued model point as a section of the base-changed fiber. -/
def geometricSection (P : Y.Pt F) : Spec (CommRingCat.of F) ⟶ Y.geometricFiber F :=
  pullback.lift P.val (𝟙 _) (P.property.trans (Category.id_comp _).symm)

omit [IsProper Y.π] in
lemma geometricSection_act (a : Id K) (P : Y.Pt F) :
    Y.geometricSection (Y.act a P) = Y.geometricSection P ≫ Y.geometricEnd F a := by
  apply pullback.hom_ext <;> simp [geometricSection, geometricEnd, act]

/-- The underlying point of the section, in the fiber over `F` itself. -/
def geometricPoint (P : Y.Pt F) : Y.geometricFiber F :=
  Y.geometricSection P (IsLocalRing.closedPoint F)

omit [IsProper Y.π] in
lemma geometricPoint_act (a : Id K) (P : Y.Pt F) :
    Y.geometricPoint (Y.act a P) = Y.geometricEnd F a (Y.geometricPoint P) := by
  rw [geometricPoint, Y.geometricSection_act]
  rfl

/-- Over an algebraically closed extension, the sections account for precisely
the closed points of the fiber. -/
def geometricPointEquiv [IsAlgClosed F] : Y.Pt F ≃ closedPoints (Y.geometricFiber F) :=
  let g := genericMap K F
  let e : Y.Pt F ≃ {p : Spec (CommRingCat.of F) ⟶ Y.geometricFiber F //
      p ≫ pullback.snd Y.π g = 𝟙 _} :=
    { toFun := fun P ↦ ⟨Y.geometricSection P, pullback.lift_snd _ _ _⟩
      invFun := fun p ↦ ⟨p.val ≫ pullback.fst Y.π g, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, p.property, Category.id_comp]⟩
      left_inv := fun _ ↦ Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun p ↦ Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans p.property.symm)) }
  e.trans (pointEquivClosedPoint (pullback.snd Y.π g))

/-- Lift a prescribed topological preimage of a geometric point. It is
itself closed because the operator has discrete fibers. -/
theorem exists_act_of_geometricEnd [IsAlgClosed F] (a : Id K) (P : Y.Pt F)
    {x : Y.geometricFiber F} (h : Y.geometricEnd F a x = Y.geometricPoint P) :
    ∃ Q : Y.Pt F, Y.geometricPoint Q = x ∧ Y.act a Q = P := by
  let e : Y.Pt F ≃ closedPoints (Y.geometricFiber F) := Y.geometricPointEquiv
  have : IsFinite (Y.geometricEnd F a) := Y.isFinite_geometricEnd F a
  have hp : IsClosed {Y.geometricPoint P} := (e P).property
  have hx : IsClosed {x} := by
    refine closure_subset_iff_isClosed.mp fun y hy ↦ ?_
    have hs := specializes_iff_mem_closure.mpr hy
    have hd := (Y.geometricEnd F a).isDiscrete_preimage_singleton (Y.geometricPoint P)
    exact (hd.eq_of_specializes hs h ((hs.map (Y.geometricEnd F a).continuous).mem_closed hp h)).symm
  obtain ⟨Q, hQ⟩ := e.surjective ⟨x, hx⟩
  have hq : Y.geometricPoint Q = x := congrArg Subtype.val hQ
  refine ⟨Q, hq, e.injective (Subtype.ext ?_)⟩
  change Y.geometricPoint (Y.act a Q) = Y.geometricPoint P
  rw [Y.geometricPoint_act, hq, h]

/-- Surjectivity holds also on the actual field-valued points over an
algebraically closed field, not just on the underlying topological space. -/
theorem stableImage_act [IsAlgClosed F] (b : Id K) :
    Y.act b '' {P : Y.Pt F | Y.geometricPoint P ∈ Y.stableImage F} =
      {P : Y.Pt F | Y.geometricPoint P ∈ Y.stableImage F} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact (Y.stableImage_image F b).le ⟨Y.geometricPoint P, hP, (Y.geometricPoint_act b P).symm⟩
  · intro P hP
    obtain ⟨x, hx, he⟩ := (Y.stableImage_image F b).ge hP
    obtain ⟨Q, hQ, rfl⟩ := Y.exists_act_of_geometricEnd b P he
    exact ⟨Q, show Y.geometricPoint Q ∈ Y.stableImage F from hQ.symm ▸ hx, rfl⟩

/-- The same translate works for every point, and all subsequent translates
remain in the stable image. -/
theorem geometricPoint_enters (P : Y.Pt F) (b : Id K) :
    Y.geometricPoint (Y.act b (Y.act Y.stableIdeal P)) ∈ Y.stableImage F := by
  rw [Y.geometricPoint_act, Y.geometricPoint_act]
  exact (Set.image_eq_iff_surjOn_mapsTo.mp (Y.stableImage_image F b)).2
    (Set.mem_range_self (Y.geometricPoint P))

variable [Algebra K ℂ]

theorem finiteOrbit_enters_stableImage {P : Y.Pt ℂ} (h : Y.FiniteOrbit P) :
    Y.FiniteOrbit (Y.act Y.stableIdeal P) ∧
      Y.geometricPoint (Y.act Y.stableIdeal P) ∈ Y.stableImage ℂ ∧
      ∀ b, Y.geometricPoint (Y.act b (Y.act Y.stableIdeal P)) ∈ Y.stableImage ℂ := by
  refine ⟨Y.finiteOrbit_act h _, ?_, Y.geometricPoint_enters P⟩
  rw [Y.geometricPoint_act]
  exact Set.mem_range_self _

/-- Finite joint orbit is preserved on lifting as well as on pushing forward.
Thus every operator is onto on the finite-orbit points in the stable image. -/
theorem finiteOrbit_stableImage_act (b : Id K) :
    Y.act b '' {P : Y.Pt ℂ | Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ} =
      {P : Y.Pt ℂ | Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ} := by
  have h := Y.stableImage_act (F := ℂ) b
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨P, ⟨ho, hp⟩, rfl⟩
    exact ⟨Y.finiteOrbit_act ho b, h.le ⟨P, hp, rfl⟩⟩
  · rintro P ⟨ho, hp⟩
    obtain ⟨Q, hQ, rfl⟩ := h.ge hp
    exact ⟨Q, ⟨(Y.finiteOrbit_act_iff b Q).mp ho, hQ⟩, rfl⟩

/-- The stable translate of the original finite-orbit locus is exactly its
intersection with the stable image. -/
theorem stableIdeal_image_finiteOrbit :
    Y.act Y.stableIdeal '' {P : Y.Pt ℂ | Y.FiniteOrbit P} =
      {P : Y.Pt ℂ | Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ} := by
  refine Set.Subset.antisymm ?_ ((Y.finiteOrbit_stableImage_act Y.stableIdeal).ge.trans
    (Set.image_mono fun _ h ↦ h.1))
  rintro _ ⟨P, hP, rfl⟩
  have h := Y.finiteOrbit_enters_stableImage (P := P) hP
  exact ⟨h.1, h.2.1⟩

end Points

#print axioms geometricFiber_nonempty
#print axioms isFinite_geometricEnd
#print axioms exists_least_range
#print axioms stableImage_eq_iInter
#print axioms stableImage_image
#print axioms stableImage_dim
#print axioms stableImage_eq_sUnion
#print axioms stableImage_top_component
#print axioms stableImage_permutes_dim
#print axioms stableImage_act
#print axioms stableIdeal_image_finiteOrbit
#print axioms finiteOrbit_enters_stableImage
end TorsionFields.Geometry.Model
