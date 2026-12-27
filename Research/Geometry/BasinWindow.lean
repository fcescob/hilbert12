import Research.Geometry.BasinControl
import Research.Geometry.ComponentPowers
import Research.Geometry.FiniteOrbitDenseTangent

/-! Passage from one arithmetic component to all points in a nonempty
open. Only those terminal points whose basins meet that open enter the
finite list. No assertion about a lift of a singular point being unique
is needed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace IsLocalRing
open StableImage
open scoped Classical
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K) [IsProper Y.π]
  {x : Y.genericFiber} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)

omit [IsProper Y.π] in
private lemma fst_supportPoint (P : Y.Pt ℂ) :
    pullback.fst Y.π (genericMap K K) (Y.supportPoint P) = Y.tangentPoint P := by
  change (Y.genericPoint P ≫ pullback.fst Y.π (genericMap K K)) (closedPoint ℂ) = _
  rw [Y.genericPoint_fst]

lemma exists_finiteOrbit_in_generic_open (V : Y.genericFiber.Opens) (hV : Nonempty V) :
    ∃ P : Y.Pt ℂ, Y.FiniteOrbit P ∧ Y.supportPoint P ∈ V := by
  have := genericMap_isPreimmersion K
  let j := pullback.fst Y.π (genericMap K K)
  obtain ⟨U,hu,he⟩ := j.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  obtain ⟨x,hx⟩ := Set.nonempty_coe_sort.mp hV
  obtain ⟨P,_,hp,ht⟩ := Y.exists_finiteOrbit_in_open ⟨U,hu⟩ ⟨j x,show x ∈ j ⁻¹' U by rwa [he]⟩
  refine ⟨P,hp,?_⟩
  rw [← SetLike.mem_coe,← he,Set.mem_preimage]
  exact (Y.fst_supportPoint P).symm ▸ (show Y.tangentPoint P ∈ U from ht)

omit [Algebra K ℂ] in
theorem exists_component_power (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a))
    (hx : x ∈ genericPoints Y.genericFiber) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, Y.geometricEnd K (a^m) x = x := by
  obtain ⟨k,hk,h⟩ := Y.exists_stableImage_exponent K
  exact ⟨k,hk,h x (closure_mem_componentsIn_of_mem (Y.stableImage_closed K) hx
    ((Set.range_eq_univ.mpr (hsurj Y.stableIdeal)).ge trivial))⟩

variable [IsReduced Y.X]

/-- The window can be shrunk in the arithmetic model, for example to
force a prescribed positive tangent rank. -/
theorem exists_basin_window (hx : x ∈ genericPoints Y.genericFiber) (hm : 0 < m)
    (A : Y.X.Opens) (hA : pullback.fst Y.π (genericMap K K) x ∈ A) :
    ∃ (U : Y.X.Opens) (V : Y.genericFiber.Opens), U ≤ A ∧ Smooth (U.ι ≫ Y.π) ∧
      Y.GenericEtaleOn U ∧ x ∈ V ∧ ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.supportPoint P ∈ V →
        Y.tangentPoint P ∈ U ∧ ∃ (q : Y.NormalPoint x) (a : Id K), Y.normalPush q = P ∧
          PoweredTerminal (Y.normalAction fix) (Y.normalAct fix a q) ∧
          Y.DensePrimeTrees fix (Y.normalAct fix a q) := by
  obtain ⟨D,hxD,sm,et⟩ := Y.exists_uniform_model_open hx hm fix
  let U := A ⊓ D
  have hs : Smooth (U.ι ≫ Y.π) := by
    rw [← Scheme.homOfLE_ι_assoc _ (show U ≤ D from inf_le_right)]
    infer_instance
  have he : Y.GenericEtaleOn U := fun a t ht hq => (et a t ht.2 hq.2).2
  have := Y.geometricFiber_self_reduced
  obtain ⟨B,hxB,hB,_⟩ := Y.normalProjection_openImmersion hx
  have : Nonempty (⊤ : (Y.normalComponent x).Opens) :=
    ⟨⟨_root_.genericPoint (Y.normalComponent x),trivial⟩⟩
  obtain ⟨W,_,hd,_,hW⟩ := Y.uniform_etale_returns hm fix ⊤
  let ν := Y.normalProjection x
  let bad := ν '' (W : Set (Y.normalComponent x))ᶜ
  have := Y.normalProjection_finite x
  have hc : IsClosed bad := ν.isClosedMap _ W.isOpen.isClosed_compl
  have hxw : x ∉ bad := by
    rintro ⟨p,hp,e⟩
    let η := _root_.genericPoint (Y.normalComponent x)
    have heq : η = p := (ν.isDiscrete_preimage_singleton x).eq_of_specializes
      (genericPoint_specializes p) (Y.normalProjection_generic x) e
    obtain ⟨q,hq⟩ := hd.nonempty
    exact hp (heq ▸ (genericPoint_specializes q).mem_open W.isOpen hq)
  let V : Y.genericFiber.Opens :=
    (pullback.fst Y.π (genericMap K K) ⁻¹ᵁ U) ⊓ B ⊓ ⟨badᶜ,hc.isOpen_compl⟩
  refine ⟨U,V,inf_le_left,hs,he,⟨⟨⟨hA,hxD⟩,hxB⟩,hxw⟩,fun P ho hp => ?_⟩
  have tp : Y.tangentPoint P ∈ U := (Y.fst_supportPoint P) ▸
    (show pullback.fst Y.π (genericMap K K) (Y.supportPoint P) ∈ U from hp.1.1)
  obtain ⟨q,rfl⟩ := Y.exists_normalPoint P (hB hp.1.2)
  have hq : q.val (closedPoint ℂ) ∈ W := by
    by_contra h
    apply hp.2
    exact ⟨_,h,by rw [supportPoint,Y.genericPoint_normalPush]; rfl⟩
  obtain ⟨a,ha⟩ := PoweredTerminal.reaches (Y.normalAction fix) Y Y.normalPush
    (Y.finite_normalPush_fiber x) (Y.normalPush_normalAct fix) ho
  have hw (c : Id K) : Etale (Y.poweredMap fix c ∣_ W) := hW _ (fix c)
  exact ⟨tp,q,a,rfl,ha,Y.densePrimeTrees_of_normalAct fix hm hd hw _ (a := a) rfl hq⟩

/-- An arithmetic component needs only a finite number of terminal points,
even when some of its geometric branches are not defined over the base. -/
theorem controlled_basin_open (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a))
    (hx : x ∈ genericPoints Y.genericFiber) {d : ℕ} (hdim : Y.dim ≤ ↑d) :
    ∃ V : Y.genericFiber.Opens, Nonempty V ∧
      Y.Controlled (Y.admitted d) {P | Y.supportPoint P ∈ V} := by
  obtain ⟨m,hm,hfix⟩ := Y.exists_component_power hsurj hx
  obtain ⟨U,V,_,_,he,hxV,H⟩ := Y.exists_basin_window hfix hx hm ⊤ trivial
  let R := {b : Y.NormalPoint x | PoweredTerminal (Y.normalAction hfix) b ∧ Y.DensePrimeTrees hfix b}
  have hfin : R.Finite := (PoweredTerminal.finite (Y.normalAction hfix) Y Y.normalPush hm
    (Y.finite_normalPush_fiber x) (Y.normalPush_normalAct hfix)).subset fun _ h => h.1
  have : Finite R := hfin.to_subtype
  have hn : Nonempty V := ⟨x,hxV⟩
  obtain ⟨P,ho,hP⟩ := Y.exists_finiteOrbit_in_generic_open V hn
  obtain ⟨hPU,q,_,hq,_⟩ := H P ho hP
  have hU : ∃ t : Y.NormalPoint x, Y.tangentPoint (Y.normalPush t) ∈ U := ⟨q,by rwa [hq]⟩
  have HC := Controlled.iUnion fun b : R => Y.controlled_normal_basin hfix hm b.property.1
    hsurj he b.property.2 hU hdim
  have cover (Q : Y.Pt ℂ) (hQ : Y.supportPoint Q ∈ V) (hf : Y.FiniteOrbit Q) :
      Q ∈ ⋃ b : R, {P | ∃ (q : Y.NormalPoint x) (a : Id K),
        Y.normalPush q = P ∧ Y.normalAct hfix a q = b.val} := by
    obtain ⟨_,p,a,hp,ht,hd⟩ := H Q hf hQ
    exact Set.mem_iUnion.mpr ⟨⟨_,ht,hd⟩,p,a,hp,rfl⟩
  refine ⟨V,hn,fun ℓ => ?_,HC.2.mono fun _ hl Q hQ hf => hl Q (cover Q hQ hf) hf⟩
  obtain ⟨N,hN,h⟩ := HC.1 ℓ
  exact ⟨N,hN,fun Q hQ hf => h Q (cover Q hQ hf) hf⟩

#print axioms exists_basin_window
#print axioms controlled_basin_open
end TorsionFields.Geometry.Model
