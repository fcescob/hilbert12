import Research.BoundaryCount
import Research.BoundaryLift
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

/-! Removing the nonproperness obstruction. A nonintegral child with integral
parent forces the entire orbit of the parent's reduction into the bad locus.
Stable local equations lift this condition to characteristic zero. The same
bound on the resulting exceptional sets works for all good primes, with the
initial level chosen *before* excluding the finitely many remaining primes. -/
namespace TorsionFields.Rigidity.Boundary

open Set Function IsLocalRing Filter

section Core

variable (M : Type*) [Monoid M] {Y : Type*} [MulAction M Y]

/-- The largest forward invariant subset of `D`. Only commutation with the
transition maps will be needed, not commutation between the operators. -/
def invariantCore (D : Set Y) : Set Y := {y | ∀ g : M, g • y ∈ D}

theorem invariantCore_subset (D : Set Y) : invariantCore M D ⊆ D :=
  fun y hy => by simpa only [one_smul] using hy (1 : M)

theorem invariantCore_stable (D : Set Y) (g : M) :
    MapsTo (g • ·) (invariantCore M D) (invariantCore M D) := by
  intro y hy h
  simpa only [mul_smul] using hy (h * g)

theorem subset_invariantCore {W D : Set Y} (h : W ⊆ D)
    (hW : ∀ g : M, MapsTo (g • ·) W W) : W ⊆ invariantCore M D :=
  fun _ hy g => h (hW g hy)

end Core

/-- Affine equations along a finite orbit. The chart may be chosen separately
for each point, using a return iterate `σ` if necessary. `U` consists of the
torsion points being evaluated, not all the points of the affine scheme. -/
structure FlatChart {X : Type*} (σ : X → X) where
  U : Set X
  stable : MapsTo σ U U
  A : Type
  B : Type
  [ringA : CommRing A]
  [ringB : CommRing B]
  [localB : IsLocalRing B]
  [noetherianB : IsNoetherianRing B]
  π : A
  J : Ideal A
  flat : J ⊓ Ideal.span {π} = Ideal.span {π} * J
  φ : A →+* A
  preserves : ∀ a ∈ J, φ a ∈ J
  q : ℕ
  two_le : 2 ≤ q
  lifts : ∀ a, π ∣ φ a - a ^ q
  point : U → A →+* B
  over : ∀ z, point z π ∈ maximalIdeal B
  equivariant : Semiconj point (stable.restrict σ U U) (fun y : A →+* B => y.comp φ)

attribute [instance] FlatChart.ringA FlatChart.ringB FlatChart.localB FlatChart.noetherianB

namespace FlatChart

variable {X : Type*} {σ : X → X} (C : FlatChart σ)

/-- Points where all the equations vanish on reduction. -/
def special : Set X :=
  {z | ∃ hz : z ∈ C.U, ∀ a ∈ C.J, C.point ⟨z, hz⟩ a ∈ maximalIdeal C.B}

/-- Points where the same equations vanish before reduction. -/
def closed : Set X := {z | ∃ hz : z ∈ C.U, C.J ≤ RingHom.ker (C.point ⟨z, hz⟩)}

/-- Periodicity of the integral evaluation is a consequence of the finite
permutation action; no orbit length appears in the hypotheses. -/
theorem special_eq_closed [Finite X] (hσ : Injective σ) : C.special = C.closed := by
  ext z
  constructor
  · rintro ⟨hz, hred⟩
    have hinj := C.stable.restrict_inj.mpr hσ.injOn
    obtain ⟨t, ht, hper⟩ := mem_periodicPts.mp (hinj.mem_periodicPts ⟨z, hz⟩)
    exact ⟨hz, periodic_lift C.two_le C.lifts C.preserves C.flat (C.over _) hred ht
      (hper.map C.equivariant)⟩
  · rintro ⟨hz, hzero⟩
    refine ⟨hz, fun a ha => ?_⟩
    rw [RingHom.mem_ker.mp (hzero ha)]
    exact Ideal.zero_mem _

end FlatChart

/-- Reduction data at one prime. Reduction is defined only for integral points.
The geometric boundary input is the single-step implication `bad`, without
any quantifier over translates, invariant core, or count estimate. -/
structure Reduction {T : ℕ → Type*} (F : ∀ j, T (j + 1) → T j) (I : ∀ j, Set (T j)) where
  M : Type
  [monoid : Monoid M]
  Y : Type
  [action : MulAction M Y]
  act : ∀ j, M →* Equiv.Perm (T j)
  commutes : ∀ j g x, F j (act (j + 1) g x) = act j g (F j x)
  preserves : ∀ j g, MapsTo (act j g) (I j) (I j)
  red : ∀ j, I j → Y
  equivariant : ∀ j g (x : I j), red j ⟨act j g x, preserves j g x.2⟩ = g • red j x
  D : Set Y
  bad : ∀ j x, x ∉ I (j + 1) → ∀ h : F j x ∈ I j, red j ⟨F j x, h⟩ ∈ D

attribute [instance] Reduction.monoid Reduction.action

namespace Reduction

variable {T : ℕ → Type*} {F : ∀ j, T (j + 1) → T j} {I E : ∀ j, Set (T j)}
  (R : Reduction F I)

/-- The scheme-to-ring bridge. Above the core one has a chart on which the
point satisfies the reduced equations. *Exact* solutions of these equations
lie in the exceptional set estimated by the torsion-grid bound. -/
def HasCharts (E : ∀ j, Set (T j)) : Prop :=
  ∀ j (y : I j), R.red j y ∈ invariantCore R.M R.D →
    ∃ (g : R.M) (C : FlatChart (R.act j g)), y.val ∈ C.special ∧ C.closed ⊆ E j

variable [∀ j, Finite (T j)]

/-- Forward preservation by a permutation on a finite level also reflects
integrality, without assuming the inverse is in the acting monoid. -/
theorem integral_iff (j : ℕ) (g : R.M) (x : T j) : R.act j g x ∈ I j ↔ x ∈ I j := by
  have himg : R.act j g '' I j = I j :=
    eq_of_subset_of_ncard_le (R.preserves j g).image_subset
      (ncard_image_of_injective _ (R.act j g).injective).ge
  refine ⟨fun h => ?_, fun h => R.preserves j g h⟩
  obtain ⟨z, hz, he⟩ := himg.symm ▸ h
  exact (R.act j g).injective he ▸ hz

/-- Apply the geometric implication to *each translate of the child*. -/
theorem parent_mem_core (j : ℕ) (x : T (j + 1)) (hx : x ∉ I (j + 1))
    (hy : F j x ∈ I j) : R.red j ⟨F j x, hy⟩ ∈ invariantCore R.M R.D := by
  intro g
  rw [← R.equivariant]
  have hbad := R.bad j (R.act (j + 1) g x) (mt (R.integral_iff _ g x).mp hx)
  rw [R.commutes] at hbad
  exact hbad (R.preserves j g hy)

theorem exceptional_parent (hcharts : R.HasCharts E) (j : ℕ) (x : T (j + 1))
    (hx : x ∉ I (j + 1)) (hy : F j x ∈ I j) : F j x ∈ E j := by
  obtain ⟨g, C, hz, he⟩ := hcharts j _ (R.parent_mem_core j x hx hy)
  rw [C.special_eq_closed (R.act j g).injective] at hz
  exact he hz

end Reduction

section Rigidity

variable {T : ℕ → Type*} [∀ j, Finite (T j)] [∀ j, Group (T j)]
  {F : ∀ j, T (j + 1) → T j} {I E : ∀ j, Set (T j)} {N q c : ℕ}

/-- One prime, with an explicit starting-level criterion. The two maps need
only agree on the integral points; neither map needs to be invertible. -/
@[to_additive additive_rigidity_at_prime]
theorem rigidity_at_prime (R : Reduction F I) (hcharts : R.HasCharts E)
    (hF : ∀ j ≥ N, UniformFibers (F j)) (hq : 2 ≤ q) (hN : 4 * c < q ^ N)
    (hE : ∀ j ≥ N, q ^ j * (E j).ncard ≤ c * Nat.card (T j)) (hstart : I N = univ)
    {j : ℕ} (hj : N ≤ j) {geometric galois : T j →* T j}
    (hagree : ∀ x ∈ I j, geometric x = galois x) :
    Nat.card (T j) < 2 * (I j).ncard ∧ geometric = galois := by
  have hb := missing_bound hq hstart hF (fun k _ => R.exceptional_parent hcharts k) hE hj
  have hm := majority_of_missing_bound hN hb
  exact ⟨hm, hom_eq_of_majority hm hagree⟩

/-- A single finite exclusion of primes works simultaneously at all later
levels. Only *pointwise* integrality away from finitely many primes is needed
initially. The exceptional sets can depend on the prime; `c` and `q` cannot. -/
@[to_additive additive_cofinite_rigidity]
theorem cofinite_rigidity {Prime : Type*} {N₀ : ℕ}
    {integral exceptional : Prime → ∀ j, Set (T j)}
    {geometric galois : Prime → ∀ j, T j →* T j}
    (hF : ∀ j ≥ N₀, UniformFibers (F j)) (hq : 2 ≤ q)
    (hgeom : ∀ᶠ r in cofinite, ∃ R : Reduction F (integral r), R.HasCharts (exceptional r))
    (hE : ∀ᶠ r in cofinite, ∀ j ≥ N₀, q ^ j * (exceptional r j).ncard ≤ c * Nat.card (T j))
    (hint : ∀ j (x : T j), ∀ᶠ r in cofinite, x ∈ integral r j)
    (hagree : ∀ᶠ r in cofinite, ∀ j ≥ N₀, ∀ x ∈ integral r j, geometric r j x = galois r j x) :
    ∃ N ≥ N₀, 4 * c < q ^ N ∧ ∀ᶠ r in cofinite, ∀ j ≥ N,
      Nat.card (T j) < 2 * (integral r j).ncard ∧ geometric r j = galois r j := by
  let N := max N₀ (4 * c)
  have h₀ : N₀ ≤ N := le_max_left _ _
  have hN : 4 * c < q ^ N := (le_max_right _ _).trans_lt (Nat.lt_pow_self hq)
  refine ⟨N, h₀, hN, ?_⟩
  have hstart : ∀ᶠ r in cofinite, ∀ x, x ∈ integral r N := eventually_all.mpr (hint N)
  filter_upwards [hgeom, hE, hstart, hagree] with r hr he hs ha
  obtain ⟨R, hc⟩ := hr
  intro j hj
  exact rigidity_at_prime R hc (fun k hk => hF k (h₀.trans hk)) hq hN
    (fun k hk => he k (h₀.trans hk)) (eq_univ_iff_forall.mpr hs) hj (ha j (h₀.trans hj))

end Rigidity

end TorsionFields.Rigidity.Boundary
