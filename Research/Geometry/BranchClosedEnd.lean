import Research.Geometry.BranchReduction
import Research.Geometry.SchemeJets

/-! Return powers act on reduced horizontal closures and on their generic
normalizations; the latter are constructed only over the field. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace CoprimeLifting
open scoped Classical
variable {X Y : Scheme.{0}} {x : X} {y : Y}

/-- The restriction to reduced closures is obtained without identifying
any dependent types by transport. -/
def onClosure (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) : pointClosure x ⟶ pointClosure y := by
  subst y
  exact pointClosureMap f x

@[reassoc]
lemma onClosure_ι (f : X ⟶ Y) (h : f x = y) :
    onClosure f h ≫ pointClosureι y = pointClosureι x ≫ f := by
  subst y
  exact pointClosureMap_ι f x

instance onClosure_dominant (f : X ⟶ Y) (h : f x = y) : IsDominant (onClosure f h) := by
  subst y
  exact pointClosureMap_dominant f x

instance onClosure_finite (f : X ⟶ Y) [IsFinite f] (h : f x = y) : IsFinite (onClosure f h) := by
  subst y
  exact pointClosureMap_finite f x

lemma onClosure_id (x : X) : onClosure (x := x) (y := x) (𝟙 X) (by rfl) = 𝟙 _ := by
  apply (cancel_mono (pointClosureι x)).mp
  exact (onClosure_ι (x := x) (y := x) (𝟙 X) rfl).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma onClosure_comp {Z : Scheme.{0}} {z : Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f x = y) (hg : g y = z) :
    onClosure (x := x) (y := z) (f ≫ g) (by rw [Scheme.Hom.comp_apply,hf,hg]) =
      onClosure f hf ≫ onClosure g hg := by
  rw [← cancel_mono (pointClosureι z),onClosure_ι,Category.assoc,onClosure_ι,
    onClosure_ι_assoc]

/-- Reduced closure commutes with an open immersion containing the given
point. This is the only compatibility needed across a local generic fibre. -/
instance pointClosureMap_open (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    IsOpenImmersion (pointClosureMap j x) := by
  let P := pullback j (pointClosureι (j x))
  let a := pullback.fst j (pointClosureι (j x))
  let b := pullback.snd j (pointClosureι (j x))
  have : IsReduced P := isReduced_of_isOpenImmersion b
  have hr : Set.range a ⊆ Set.range (pointClosureι x) := by
    rw [range_pointClosureι]
    rintro _ ⟨z,rfl⟩
    apply specializes_iff_mem_closure.mp
    apply j.isEmbedding.isInducing.specializes_iff.mp
    apply specializes_iff_mem_closure.mpr
    rw [← Scheme.Hom.comp_apply, show a ≫ j = b ≫ pointClosureι (j x) from pullback.condition,
      Scheme.Hom.comp_apply,← range_pointClosureι]
    exact Set.mem_range_self _
  obtain ⟨q,hq⟩ := StableClosure.exists_lift (pointClosureι x) a hr
  let l := pullback.lift (pointClosureι x) (pointClosureMap j x) (pointClosureMap_ι j x).symm
  have hla : l ≫ a = pointClosureι x := pullback.lift_fst ..
  have : IsIso l := ⟨q,by rw [← cancel_mono (pointClosureι x),Category.assoc,hq,hla,Category.id_comp],
    by rw [← cancel_mono a,Category.assoc,hla,hq,Category.id_comp]⟩
  rw [show pointClosureMap j x = l ≫ b from (pullback.lift_snd ..).symm]
  infer_instance

lemma closure_square {f : X ⟶ X} {g : Y ⟶ Y} {j : X ⟶ Y}
    (sq : f ≫ j = j ≫ g) (hf : f x = x) (hg : g (j x) = j x) :
    onClosure f hf ≫ pointClosureMap j x = pointClosureMap j x ≫ onClosure g hg := by
  rw [← cancel_mono (pointClosureι (j x)),Category.assoc,pointClosureMap_ι,onClosure_ι_assoc,
    Category.assoc,onClosure_ι,pointClosureMap_ι_assoc,sq]

section Model
open Disk IsLocalRing VerticalDegree
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : Y ⟶ Spec (CommRingCat.of O)} {p : O} {Q : ℕ} [IsProper π]
  {f : X ⟶ X} [IsFinite f] {g : Y ⟶ Y} [IsFinite g]

/-- A horizontal subvariety fixed by the generic map is automatically
proper flat over the DVR after closure. The normalized generic endomorphism
has the predicted pure-power degree and expands every unramified fibre. -/
theorem normalized_closure_expands (h : Reduces π g p Q) (hp : maximalIdeal O = Ideal.span {p})
    (hQ : 1 < Q) (j : X ⟶ Y) [IsOpenImmersion j]
    (hj : ∀ t : X, π (j t) = (⊥ : PrimeSpectrum O)) (sq : f ≫ j = j ≫ g)
    (hf : f x = x) {k : Type} [Field k] [CharZero k]
    (u : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType u] :
    degree (normalLift (onClosure f hf)) = Q ^ pointTrdeg π (j x) ∧
      Expands (normalLift (onClosure f hf)) := by
  have hg : g (j x) = j x := (congrArg (fun t : X ⟶ Y => t x) sq.symm).trans (congrArg j hf)
  have := pointClosure_flat π _ (hj x)
  have := pointClosure_proper π (j x)
  have := normalMap_finite (pointClosure x) (pointClosureι x ≫ u)
  have := LocallyOfFiniteType.isLocallyNoetherian (normalMap (pointClosure x) ≫ pointClosureι x ≫ u)
  have h' := h.restrict (pointClosureι (j x)) (onClosure g hg) (onClosure_ι g hg)
  have hu (z : pointClosure x) : pointClosureπ π (j x) (pointClosureMap j x z) =
      (⊥ : PrimeSpectrum O) := by
    have he := congrArg (fun t : pointClosure x ⟶ Y => t z) (pointClosureMap_ι j x)
    exact (congrArg π he).trans (hj (pointClosureι x z))
  have he := expands_of_generic_cover (g := normalLift (onClosure f hf)) h' hp hQ
    (normalVariety_integrallyClosed _) (normalMap (pointClosure x)) (pointClosureMap j x) hu
    (by rw [normalLift_normalMap_assoc,closure_square sq hf hg])
  exact ⟨he.1.trans (congrArg (Q ^ ·) (genericDimension_pointClosure π (j x))),he.2⟩
end Model

#print axioms pointClosureMap_open
#print axioms normalized_closure_expands
end TorsionFields.Geometry.VerticalBranch
