import Research.Geometry.RankRay
import Research.Geometry.TangentMatrixChange

/-! Return ideals fixing longer finite lists of inverse points. Agreement on
the tower is tested only against the identity, even in the proof of the
principal fractional ratio law. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge NumberField Filter
open ConductorPower
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Submonoid (Id K)} {m : Modulus K}

/-- The submonoid contains the kernel on ideals prime to the level. -/
def ContainsRay (S : Submonoid (Id K)) (m : Modulus K) : Prop :=
  ∀ a : PrimeTo m, idealClass m a = 1 → awayId a ∈ S

lemma ContainsRay.mono (h : ContainsRay S m) {n : Modulus K} (hmn : m.Divides n) :
    ContainsRay S n := by
  intro a ha
  exact h (primeToMap hmn a) (by rw [← rayClassMap_idealClass,ha,map_one])

lemma ContainsRay.pair (h : ContainsRay S m) (x : principalRayUnits m) :
    ∃ a b : S, PrincipalRatio a.val b.val x.val := by
  obtain ⟨a,b,hab,ha,hb⟩ := exists_principalRatio_of_ray (mem_principalRayUnits.mp x.property)
  exact ⟨⟨_,h a ha⟩,⟨_,h b hb⟩,hab⟩

variable {G : Type*} [CommGroup G]

lemma ContainsRay.exists_hom (h : ContainsRay S m) (f : S →* G) :
    ∃ g : principalRayUnits m →* G, ∀ (x : principalRayUnits m) (a b : S),
      PrincipalRatio a.val b.val x.val → g x = f a / f b := by
  choose a b hab using h.pair
  let r (x) := f (a x) / f (b x)
  have he (x : principalRayUnits m) (c d : S) (hcd : PrincipalRatio c.val d.val x.val) :
      r x = f c / f d := by
    have he : a x * d = c * b x := Subtype.ext ((hab x).eq_cross hcd)
    dsimp only [r]
    rw [div_eq_div_iff_mul_eq_mul,← map_mul,← map_mul,he]
  refine ⟨MonoidHom.mk' r (fun x y => ?_),he⟩
  rw [he _ (a x*a y) (b x*b y) ((hab x).mul (hab y)),map_mul,map_mul,mul_div_mul_comm]

namespace Model
variable [Algebra K ℂ] (Y : Model K) (P : Y.Pt ℂ) (v : Place K)

/-- Filter on any prescribed monoid of operators. -/
def towerFilter (S : Submonoid (Id K)) : Filter S where
  sets := {U | ∃ t : Finset (Y.Pt ℂ), ↑t ⊆ Y.tower P v ∧
    ∀ a : S, (∀ Q ∈ t, Y.act a.val Q = Q) → a ∈ U}
  univ_sets := ⟨∅,by simp,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨t,ht,hu⟩ h
    exact ⟨t,ht,fun a ha => h (hu a ha)⟩
  inter_sets := by
    rintro U V ⟨t,ht,hu⟩ ⟨s,hs,hv⟩
    refine ⟨t ∪ s,by rw [Finset.coe_union]; exact Set.union_subset ht hs,fun a ha => ?_⟩
    exact ⟨hu a fun Q hQ => ha Q (Finset.mem_union_left _ hQ),
      hv a fun Q hQ => ha Q (Finset.mem_union_right _ hQ)⟩

instance towerFilter_neBot : (Y.towerFilter P v S).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have he : (∅ : Set S) ∈ Y.towerFilter P v S := by rw [h]; trivial
  obtain ⟨_,_,hf⟩ := he
  exact hf 1 fun Q _ => Y.act_one Q

variable {P v}

theorem eventually_act_eq {Q : Y.Pt ℂ} (h : Q ∈ Y.tower P v) :
    ∀ᶠ a : S in Y.towerFilter P v S, Y.act a.val Q = Q :=
  ⟨{Q},by simpa,fun _ ha => ha _ (Finset.mem_singleton_self Q)⟩

theorem towerFilter_mono {T : Submonoid (Id K)} (h : T ≤ S) :
    Tendsto (Submonoid.inclusion h) (Y.towerFilter P v T) (Y.towerFilter P v S) := by
  rintro U ⟨t,ht,hu⟩
  exact ⟨t,ht,fun a ha => hu (Submonoid.inclusion h a) ha⟩

variable [AlgebraicGeometry.IsProper Y.π]
  (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m) (hs : m.realPlaces = Finset.univ)
  (hc : ContainsRay S m)

set_option maxHeartbeats 900000 in
include ho hu hs hc in
/-- The two ideals representing a fractional principal ray can both be
taken to act trivially on any one finite list. -/
theorem tower_raySmall {W : S → S → Prop}
    (h : ∀ᶠ a in (Y.towerFilter P v S) ×ˢ (Y.towerFilter P v S), W a.1 a.2) :
    RaySmall m (fun x => ∃ a b : S, PrincipalRatio a.val b.val x.val ∧ W a b) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
  obtain ⟨t,ht,ht'⟩ := inter_mem hU hV
  obtain ⟨n,hn,_,he⟩ := Y.agree_on_finite_tower ho hu hs t ht
  let l := m.lcm n
  have hl : m.Divides l := m.divides_lcm_left n
  have hn' : n.Divides l := m.divides_lcm_right n
  have hL : (finiteExponents l).support ⊆ (finiteExponents m).support :=
    support_lcm_subset (Finset.Subset.refl _) hn
  refine ⟨l,hL,by rw [hs]; exact Finset.subset_univ _,fun x hx => ?_⟩
  have hfix (a : PrimeTo l) (ha : idealClass l a = 1) :
      (⟨awayId a,hc.mono hl a ha⟩ : S) ∈ U ∩ V := by
    apply ht'
    obtain ⟨z,hz,hza⟩ := (DivisionPoints.RayGroup.idealClass_eq_iff a 1).mp (ha.trans (map_one _).symm)
    let α : Kˣ := Units.mk0 _ (DivisionPoints.RayGroup.rayCongruentOne_ne_zero hz)
    have hr : PrincipalRatio (awayId (primeToMap hl a)) (awayId (1 : PrimeTo m)) α :=
      (principalRatio_iff _ _ _).mpr hza
    intro Q hQ
    exact (he _ _ α hr (rayCongruentOne_of_divides hn' hz) Q hQ).trans (Y.act_one Q)
  obtain ⟨a,b,hab,ha,hb⟩ := exists_principalRatio_of_ray (m := l) (α := x.val) hx
  exact ⟨⟨_,hc.mono hl a ha⟩,⟨_,hc.mono hl b hb⟩,hab,
    hUV (a := (⟨_,hc.mono hl a ha⟩,⟨_,hc.mono hl b hb⟩)) ⟨(hfix a ha).1,(hfix b hb).2⟩⟩

end Model

#print axioms ContainsRay.exists_hom
#print axioms Model.tower_raySmall
end TorsionFields.Geometry
