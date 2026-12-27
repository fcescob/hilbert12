import Research.Geometry.Base
import Research.Geometry.CMGoodModel
import Universal.Automorphisms
import Lib.Shimura.WeakNeron.ProperTorsion.ClosedDimension

/-! The integral CM space over a smaller number ring, before taking a quotient. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField New New.ModelDescent
open TopologicalSpace Topology
set_option maxHeartbeats 1500000

/-- The nonempty affine opens have the prescribed dimension. Every specialization
chain can be measured in such a chart around its most special point. -/
private theorem smooth_dimension {k : Type} [Field k] {X : Scheme.{0}} [Nonempty X]
    {f : X ⟶ Spec (.of k)} {n : ℕ} (hf : SmoothOfRelativeDimension n f) :
    topologicalKrullDim X = n := by
  have chart (x : X) : ∃ U : X.Opens, x ∈ U ∧ topologicalKrullDim (U : Scheme) = n := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    replace hU : IsAffineOpen U := hU
    refine ⟨U, hx, (IsHomeomorph.topologicalKrullDim_eq _
      hU.isoSpec.hom.homeomorph.isHomeomorph).trans ?_⟩
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)).trans
      (WeakNeron.ProperTorsion.ringKrullDim_affineOpen k X f n hf U hU ⟨x, hx⟩)
  have dim (Y : Scheme.{0}) : topologicalKrullDim Y = Order.krullDim Y :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))
  apply le_antisymm
  · rw [dim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    obtain ⟨U, hx, hu⟩ := chart x
    rw [← hu, dim]
    let y : (U : Scheme) := ⟨x, hx⟩
    exact (WithBot.coe_le_coe.mpr (coheight_eq_of_isOpenImmersion (x := y) U.ι).le).trans
      (Order.coheight_le_krullDim y)
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U, _, hu⟩ := chart x
    exact hu.ge.trans U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {L : IntermediateField K ℂ} [NumberField L]

/-- Localizing `𝓞 L` at the nonzero elements of `𝓞 K` gives `L`. -/
private theorem generic_square (L : IntermediateField K ℂ) [NumberField L] :
    IsPullback (genericMap L L) (specMap (algebraMap K L))
      (specMap (algebraMap (𝓞 K) (𝓞 L))) (genericMap K K) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout (𝓞 K) (𝓞 L) K L)

/-- A complex point of the integer base over the distinguished point of `K`
chooses an embedding of `L` over `K`, hence an automorphism of `ℂ/K` on that base. -/
private theorem base_point (p : Spec (.of ℂ) ⟶ Base L)
    (hp : p ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) = genericMap K ℂ) :
    ∃ γ : Gal(ℂ/K), specMap γ.toRingHom ≫ complexPoint L.val.toRingHom = p := by
  have e : p ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) =
      specMap (algebraMap K ℂ) ≫ genericMap K K := hp.trans (spMap_comp_eq rfl).symm
  let q := (generic_square L).lift p (specMap (algebraMap K ℂ)) e
  obtain ⟨φ, hφ⟩ := Spec.map_surjective q
  have h : Spec.map φ ≫ specMap (algebraMap K L) = specMap (algebraMap K ℂ) := by
    rw [hφ]
    exact (generic_square L).lift_snd _ _ e
  have hc : φ.hom.comp (algebraMap K L) = algebraMap K ℂ := by
    change Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map _ at h
    rw [← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let i : L →ₐ[K] ℂ := { φ.hom with commutes' := fun x ↦ RingHom.congr_fun hc x }
  obtain ⟨γ, hγ⟩ := exists_complex_aut_between L.val i
  have hq : specMap γ.toRingHom ≫ specMap L.val.toRingHom = q :=
    (spMap_comp_eq (show γ.toRingHom.comp L.val.toRingHom = i.toRingHom from RingHom.ext hγ)).trans hφ
  refine ⟨γ, ?_⟩
  rw [show complexPoint L.val.toRingHom = specMap L.val.toRingHom ≫ genericMap L L from
    (spMap_comp_eq rfl).symm, ← Category.assoc, hq]
  exact (generic_square L).lift_fst _ _ e

namespace GoodModel
variable {E : Type} [Field E] [CMType E] (G : GoodModel E L L.val.toRingHom)

/-- Regard the same integral scheme as a space over `𝓞 K`. -/
def spaceMap : G.A.left ⟶ Base K := G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L))

instance spaceMap_flat : Flat G.spaceMap := by
  have : Flat (specMap (algebraMap (𝓞 K) (𝓞 L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  unfold spaceMap
  infer_instance

instance spaceMap_proper : IsProper G.spaceMap := by
  have : IsFinite (specMap (algebraMap (𝓞 K) (𝓞 L))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  unfold spaceMap
  infer_instance

/-- Composition with the finite base map does not multiply the generic dimension. -/
theorem spaceMap_dim : topologicalKrullDim (pullback G.spaceMap (genericMap K K) : Scheme) =
    ↑(Fintype.card (InfinitePlace E)) := by
  let H := (Over.pullback (genericMap L L)).obj G.A
  have : Nonempty H.left := ⟨(0 : 𝟙_ _ ⟶ H).left (IsLocalRing.closedPoint L)⟩
  have sq := IsPullback.of_hasPullback G.A.hom (genericMap L L)
  have hd : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) H.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback sq G.dim
  let e := (sq.paste_vert (generic_square L)).isoPullback
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans
    (smooth_dimension hd)

/-- All complex points over `K` arise by reparametrizing a point on the marked fibre. -/
theorem exists_spacePoint (P : Spec (.of ℂ) ⟶ G.A.left) (hP : P ≫ G.spaceMap = genericMap K ℂ) :
    ∃ (γ : Gal(ℂ/K)) (x : 𝟙_ _ ⟶ G.X), specMap γ.toRingHom ≫ x.left ≫ G.q.left = P := by
  obtain ⟨γ, hγ⟩ := base_point (P ≫ G.A.hom) ((Category.assoc ..).trans hP)
  let t := specMap γ.toRingHom
  have : IsIso t := inferInstanceAs (IsIso (Spec.map γ.toRingEquiv.toCommRingCatIso.hom))
  have e : (inv t ≫ P) ≫ G.A.hom = 𝟙 _ ≫ complexPoint L.val.toRingHom := by
    rw [Category.assoc, ← hγ, IsIso.inv_hom_id_assoc, Category.id_comp]
  let sq := G.cartesian.isPullback
  let x : 𝟙_ _ ⟶ G.X := Over.homMk (sq.lift _ _ e) (sq.lift_snd _ _ e)
  have hx : x.left ≫ G.q.left = inv t ≫ P := sq.lift_fst _ _ e
  exact ⟨γ, x, (congrArg (t ≫ ·) hx).trans (IsIso.hom_inv_id_assoc t P)⟩

#print axioms spaceMap_flat
#print axioms spaceMap_proper
#print axioms spaceMap_dim
#print axioms exists_spacePoint
end GoodModel
end TorsionFields.Geometry.CMModel
