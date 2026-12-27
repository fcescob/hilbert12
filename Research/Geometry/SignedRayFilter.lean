import Research.Geometry.TowerFilter

/-! Return to the identity along signed principal rays, retaining the same bad primes. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {m n l : Modulus K}

/-- The nonzero integral ideals in the signed ray kernel. -/
def rayMonoid (m : Modulus K) : Submonoid (Id K) where
  carrier := {a | ∃ b : PrimeTo m, idealClass m b = 1 ∧ awayId b = a}
  one_mem' := ⟨1,map_one _,rfl⟩
  mul_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,by rw [map_mul,hx,hy,← map_one (idealClass m),← map_mul,one_mul],rfl⟩

lemma mem_rayMonoid (a : Id K) :
    a ∈ rayMonoid m ↔ ∃ b : PrimeTo m, idealClass m b = 1 ∧ awayId b = a := Iff.rfl

lemma containsRay_rayMonoid (m : Modulus K) : ContainsRay (rayMonoid m) m :=
  fun a h => ⟨a,h,rfl⟩

lemma rayMonoid_le (h : m.Divides n) : rayMonoid n ≤ rayMonoid m := by
  rintro a ⟨x,hx,rfl⟩
  exact (containsRay_rayMonoid m).mono h x hx

lemma primeTo_of_mem_rayMonoid {a : Id K} (ha : a ∈ rayMonoid m) : a.val ∈ PrimeTo m := by
  obtain ⟨x,-,rfl⟩ := ha
  exact x.property

/-- Refinement with no new finite places. Real places will already be present
when the analytic estimate is applied. -/
def Deeper (m n : Modulus K) : Prop :=
  m.Divides n ∧ (finiteExponents n).support ⊆ (finiteExponents m).support

lemma Deeper.refl (m : Modulus K) : Deeper m m := ⟨m.divides_reflexive,Finset.Subset.refl _⟩

lemma Deeper.trans (h : Deeper m n) (h' : Deeper n l) : Deeper m l :=
  ⟨⟨h'.1.1.trans h.1.1,h.1.2.trans h'.1.2⟩,h'.2.trans h.2⟩

lemma Deeper.lcm (h : Deeper m n) (h' : Deeper m l) : Deeper m (n.lcm l) :=
  ⟨⟨(n.divides_lcm_left l).1.trans h.1.1,h.1.2.trans (n.divides_lcm_left l).2⟩,
    support_lcm_subset h.2 h'.2⟩

lemma Deeper.subset (h : Deeper m n) : rayMonoid n ≤ rayMonoid m := rayMonoid_le h.1

/-- Identity neighbourhoods for testing a multiplicative matrix action. -/
def signedRayFilter (m : Modulus K) : Filter (rayMonoid m) where
  sets := {s | ∃ n : Modulus K, Deeper m n ∧ ∀ a : rayMonoid m, a.val ∈ rayMonoid n → a ∈ s}
  univ_sets := ⟨m,.refl _,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n,hn,h⟩ hs
    exact ⟨n,hn,fun a ha => hs (h a ha)⟩
  inter_sets := by
    rintro _ _ ⟨n,hn,h⟩ ⟨l,hl,g⟩
    exact ⟨n.lcm l,hn.lcm hl,fun a ha => ⟨h a (rayMonoid_le (n.divides_lcm_left l) ha),
      g a (rayMonoid_le (n.divides_lcm_right l) ha)⟩⟩

lemma eventually_signedRayFilter {P : rayMonoid m → Prop} :
    (∀ᶠ a in signedRayFilter m, P a) ↔
    ∃ n : Modulus K, Deeper m n ∧ ∀ a : rayMonoid m, a.val ∈ rayMonoid n → P a := Iff.rfl

instance (m : Modulus K) : (signedRayFilter m).NeBot :=
  neBot_iff.mpr fun h => by
    have he : (∅ : Set (rayMonoid m)) ∈ signedRayFilter m := by rw [h]; trivial
    obtain ⟨n,_,hn⟩ := he
    exact hn 1 (rayMonoid n).one_mem

lemma Deeper.eventually (h : Deeper m n) :
    ∀ᶠ a in signedRayFilter m, a.val ∈ rayMonoid n := ⟨n,h,fun _ ha => ha⟩

lemma Deeper.changeBase (h : Deeper m n) {k : Modulus K} (hk : Deeper m k) :
    Deeper n (n.lcm k) := by
  refine ⟨n.divides_lcm_left k,support_lcm_subset (Finset.Subset.refl _) ?_⟩
  apply hk.2.trans
  intro v hv
  rw [mem_finiteExponents_support,Ideal.dvd_iff_le] at hv ⊢
  exact h.1.1.trans hv

lemma Deeper.tendsto (h : Deeper m n) :
    Tendsto (Submonoid.inclusion h.subset) (signedRayFilter n) (signedRayFilter m) := by
  rintro s ⟨k,hk,hs⟩
  exact ⟨n.lcm k,h.changeBase hk,fun a ha =>
    hs (Submonoid.inclusion h.subset a) (rayMonoid_le (n.divides_lcm_right k) ha)⟩

#print axioms Deeper.tendsto
end TorsionFields.Geometry
