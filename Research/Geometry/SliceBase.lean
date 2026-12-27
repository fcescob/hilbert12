import Research.Geometry.BlockTest
import Research.Geometry.ReducedBaseEnd

/-! Horizontal closures with only the maps which actually preserve them.
In particular no Frobenius operator at an excluded prime is invented. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField VerticalBranch
open scoped Classical
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
  {x y z : Y.genericFiber} {a b : Id K}

abbrev arithmeticPoint (x : Y.genericFiber) : Y.X := pullback.fst Y.π (genericMap K K) x
abbrev slice (x : Y.genericFiber) := pointClosure (Y.arithmeticPoint x)
abbrev sliceEmb (x : Y.genericFiber) := pointClosureι (Y.arithmeticPoint x)
def sliceBase (x : Y.genericFiber) : Y.slice x ⟶ Base K := Y.sliceEmb x ≫ Y.π

lemma arithmeticPoint_over (x : Y.genericFiber) :
    Y.π (Y.arithmeticPoint x) = (⊥ : PrimeSpectrum (𝓞 K)) := by
  change (pullback.fst Y.π (genericMap K K) ≫ Y.π) x = _
  rw [pullback.condition,Scheme.Hom.comp_apply,genericMap_apply]

lemma arithmeticPoint_map (ha : Y.genericEnd a x = y) :
    Y.ψ a (Y.arithmeticPoint x) = Y.arithmeticPoint y := by
  change (pullback.fst Y.π (genericMap K K) ≫ Y.ψ a) x = _
  rw [← Y.genericEnd_fst,Scheme.Hom.comp_apply,ha]

instance sliceBase_flat (x : Y.genericFiber) : Flat (Y.sliceBase x) :=
  pointClosure_flat Y.π _ (Y.arithmeticPoint_over x)

instance sliceBase_proper [IsProper Y.π] (x : Y.genericFiber) : IsProper (Y.sliceBase x) :=
  pointClosure_proper Y.π _

/-- The arrow need not have the same source and target. In particular we
can map an arbitrary transient subvariety into the stable image. -/
def sliceArrow (ha : Y.genericEnd a x = y) : Y.slice x ⟶ Y.slice y :=
  onClosure (Y.ψ a) (Y.arithmeticPoint_map ha)

@[reassoc (attr := simp)] lemma sliceArrow_emb (ha : Y.genericEnd a x = y) :
    Y.sliceArrow ha ≫ Y.sliceEmb y = Y.sliceEmb x ≫ Y.ψ a := onClosure_ι _ _

@[reassoc (attr := simp)] lemma sliceArrow_over (ha : Y.genericEnd a x = y) :
    Y.sliceArrow ha ≫ Y.sliceBase y = Y.sliceBase x := by
  rw [sliceBase,sliceArrow_emb_assoc,Y.over,sliceBase]

instance sliceArrow_dominant (ha : Y.genericEnd a x = y) : IsDominant (Y.sliceArrow ha) :=
  onClosure_dominant _ _

instance sliceArrow_surjective [IsProper Y.π] (ha : Y.genericEnd a x = y) :
    Surjective (Y.sliceArrow ha) := by
  have : IsProper (Y.sliceArrow ha ≫ Y.sliceBase y) := by rw [Y.sliceArrow_over]; infer_instance
  have : IsProper (Y.sliceArrow ha) := .of_comp _ (Y.sliceBase y)
  exact surjective_of_isDominant_of_isClosed_range _ (Y.sliceArrow ha).isClosedMap.isClosed_range

lemma sliceArrow_comp (ha : Y.genericEnd a x = y) (hb : Y.genericEnd b y = z)
    (hc : Y.genericEnd (a*b) x = z) : Y.sliceArrow ha ≫ Y.sliceArrow hb = Y.sliceArrow hc := by
  rw [← cancel_mono (Y.sliceEmb z),Category.assoc,Y.sliceArrow_emb,Y.sliceArrow_emb_assoc,
    Y.sliceArrow_emb,Y.mul]

lemma sliceArrow_pow (ha : Y.genericEnd a x = x) (k : ℕ) (hk : Y.genericEnd (a^k) x = x) :
    Y.sliceArrow hk = End.of (Y.sliceArrow ha) ^ k := by
  induction k with
  | zero =>
    rw [← cancel_mono (Y.sliceEmb x),Y.sliceArrow_emb,pow_zero,pow_zero,Y.one,End.one_def,
      Category.id_comp,Category.comp_id]
  | succ k ih =>
    have he := Y.geometricEnd_pow_fixed ha k
    have hl : Y.genericEnd (a*a^k) x = x := by rw [← pow_succ']; exact hk
    have eq : Y.sliceArrow hk = Y.sliceArrow hl := by
      rw [← cancel_mono (Y.sliceEmb x),Y.sliceArrow_emb,Y.sliceArrow_emb,pow_succ']
    rw [eq,← Y.sliceArrow_comp ha he hl,ih he,pow_succ,End.mul_def]

section Change
variable {T : Scheme.{0}} (g : T ⟶ Base K)

abbrev sliceFiber (x : Y.genericFiber) := pullback (Y.sliceBase x) g

def sliceInclusion (x : Y.genericFiber) : Y.sliceFiber g x ⟶ pullback Y.π g :=
  pullback.lift (pullback.fst (Y.sliceBase x) g ≫ Y.sliceEmb x) (pullback.snd (Y.sliceBase x) g)
    (by rw [Category.assoc,← sliceBase,pullback.condition])

@[reassoc (attr := simp)] lemma sliceInclusion_fst (x : Y.genericFiber) :
    Y.sliceInclusion g x ≫ pullback.fst Y.π g = pullback.fst (Y.sliceBase x) g ≫ Y.sliceEmb x :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma sliceInclusion_snd (x : Y.genericFiber) :
    Y.sliceInclusion g x ≫ pullback.snd Y.π g = pullback.snd (Y.sliceBase x) g := pullback.lift_snd ..

lemma sliceInclusion_square (x : Y.genericFiber) : IsPullback (pullback.fst (Y.sliceBase x) g)
    (Y.sliceInclusion g x) (Y.sliceEmb x) (pullback.fst Y.π g) := by
  refine .of_bot ?_ (Y.sliceInclusion_fst g x).symm (.of_hasPullback Y.π g)
  rw [Y.sliceInclusion_snd,← sliceBase]
  exact .of_hasPullback _ _

instance sliceInclusion_closed (x : Y.genericFiber) : IsClosedImmersion (Y.sliceInclusion g x) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (Y.sliceInclusion_square g x) inferInstance

/-- Pull back an arrow at any place, including the arithmetic generic fibre. -/
def sliceMap (ha : Y.genericEnd a x = y) : Y.sliceFiber g x ⟶ Y.sliceFiber g y :=
  pullback.lift (pullback.fst (Y.sliceBase x) g ≫ Y.sliceArrow ha) (pullback.snd (Y.sliceBase x) g)
    (by rw [Category.assoc,Y.sliceArrow_over,pullback.condition])

@[reassoc (attr := simp)] lemma sliceMap_fst (ha : Y.genericEnd a x = y) :
    Y.sliceMap g ha ≫ pullback.fst (Y.sliceBase y) g = pullback.fst (Y.sliceBase x) g ≫ Y.sliceArrow ha :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma sliceMap_snd (ha : Y.genericEnd a x = y) :
    Y.sliceMap g ha ≫ pullback.snd (Y.sliceBase y) g = pullback.snd (Y.sliceBase x) g :=
  pullback.lift_snd ..

lemma sliceMap_square (ha : Y.genericEnd a x = y) : IsPullback (pullback.fst (Y.sliceBase x) g)
    (Y.sliceMap g ha) (Y.sliceArrow ha) (pullback.fst (Y.sliceBase y) g) := by
  refine .of_bot ?_ (Y.sliceMap_fst g ha).symm (.of_hasPullback (Y.sliceBase y) g)
  rw [Y.sliceMap_snd,Y.sliceArrow_over]
  exact .of_hasPullback _ _

instance sliceMap_surjective [IsProper Y.π] (ha : Y.genericEnd a x = y) : Surjective (Y.sliceMap g ha) :=
  MorphismProperty.of_isPullback (P := @Surjective) (Y.sliceMap_square g ha) inferInstance

@[reassoc] lemma sliceMap_inclusion (ha : Y.genericEnd a x = y) :
    Y.sliceMap g ha ≫ Y.sliceInclusion g y = Y.sliceInclusion g x ≫ Y.baseEnd g a := by
  apply pullback.hom_ext <;> simp

lemma sliceMap_commute (ha : Y.genericEnd a x = x) (hb : Y.genericEnd b x = y)
    (ha' : Y.genericEnd a y = y) :
    Y.sliceMap g ha ≫ Y.sliceMap g hb = Y.sliceMap g hb ≫ Y.sliceMap g ha' := by
  rw [← cancel_mono (Y.sliceInclusion g y),Category.assoc,Category.assoc,
    Y.sliceMap_inclusion g hb,Y.sliceMap_inclusion g ha',Y.sliceMap_inclusion_assoc,
    Y.sliceMap_inclusion_assoc,← Y.baseEnd_mul,← Y.baseEnd_mul,mul_comm]

end Change

lemma sliceMap_finite [IsProper Y.π] (ha : Y.genericEnd a x = y) :
    IsFinite (Y.sliceMap (genericMap K K) ha) := by
  have := Y.isFinite_genericEnd a
  apply (IsFinite.comp_iff (g := Y.sliceInclusion (genericMap K K) y)).mp
  rw [Y.sliceMap_inclusion]
  exact inferInstanceAs (IsFinite (Y.sliceInclusion _ x ≫ Y.genericEnd a))

lemma range_sliceInclusion (x : Y.genericFiber) :
    Set.range (Y.sliceInclusion (genericMap K K) x) = closure {x} := by
  have := genericMap_isPreimmersion K
  have h := Scheme.image_preimage_eq_of_isPullback (Y.sliceInclusion_square (genericMap K K) x) Set.univ
  rw [Set.preimage_univ,Set.image_univ,Set.image_univ,range_pointClosureι] at h
  rw [h, (pullback.fst Y.π (genericMap K K)).isEmbedding.closure_eq_preimage_closure_image,
    Set.image_singleton]

#print axioms sliceMap_surjective
#print axioms sliceMap_commute
#print axioms sliceMap_finite
#print axioms range_sliceInclusion
end TorsionFields.Geometry.Model
