import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith

/-! The numerical Jacobian equation on prime divisors. We do not assume that
ramified divisors have finite forward orbits, or that the fibers are finite. -/
namespace TorsionFields.Rigidity.Orbifold

open Function Set

variable {D : Type*}

/-- `f` pushes prime divisors forward; `e` is the index at the source. -/
structure Jacobian (f : D → D) (e : D → ℕ) (δ : D →₀ ℚ) : Prop where
  surjective : Surjective f
  one_le : ∀ i, 1 ≤ e i
  nonneg : ∀ i, 0 ≤ δ i
  equation : ∀ i, (e i : ℚ) * δ (f i) = δ i + e i - 1
  no_unramified : ∀ s : Set D, s.Finite → s.Nonempty → f ⁻¹' s = s →
    (∀ i ∈ s, e i = 1) → False

/-- Only positive forward images count: a ramified divisor itself need not
belong to the support. -/
def forwardImages (f : D → D) (R : Set D) (N : ℕ) : Set D :=
  {y | ∃ i ∈ R, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ f^[n] i = y}

def mass (δ : D →₀ ℚ) (degree : D → ℚ) : ℚ :=
  ∑ i ∈ δ.support, δ i * degree i

variable {f : D → D} {e : D → ℕ} {δ : D →₀ ℚ} {i : D} {n : ℕ}

/-- Before the first positive hit of a target no two positive iterates can
coincide. A finite set containing them therefore bounds the first hit. -/
private theorem shorten {s : Set D} (hs : s.Finite) (h : ∀ k : ℕ, 0 < k → f^[k] i ∈ s)
    (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ k ≤ s.ncard ∧ f^[k] i = f^[n] i := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ f^[k] i = f^[n] i := ⟨n, hn, rfl⟩
  let k := Nat.find hex
  have hk : 0 < k ∧ f^[k] i = f^[n] i := Nat.find_spec hex
  have order (a b : ℕ) (ha : 0 < a) (hb : b ≤ k) (hab : f^[a] i = f^[b] i) : b ≤ a := by
    have hmin : k ≤ k - b + a := by
      apply Nat.find_min' hex
      refine ⟨by omega, ?_⟩
      rw [iterate_add_apply, hab, ← iterate_add_apply, Nat.sub_add_cancel hb, hk.2]
    omega
  have inj : InjOn (fun a => f^[a] i) (Ioc 0 k) := by
    intro a ha b hb hab
    exact le_antisymm (order b a hb.1 ha.2 hab.symm) (order a b ha.1 hb.2 hab)
  refine ⟨k, hk.1, ?_, hk.2⟩
  simpa using ncard_le_ncard_of_injOn _ (fun a ha => h a ha.1) inj hs

namespace Jacobian

variable (J : Jacobian f e δ)
include J

theorem eq_of_unramified (hi : e i = 1) : δ (f i) = δ i := by
  simpa [hi] using J.equation i

theorem half_le_image (hi : 1 < e i) : 1 / 2 ≤ δ (f i) := by
  have he : (2 : ℚ) ≤ e i := by exact_mod_cast (show 2 ≤ e i from hi)
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < e i by linarith)
  rw [J.equation]
  linarith [J.nonneg i]

theorem mapsTo_support : MapsTo f (δ.support : Set D) δ.support := by
  intro x hx
  apply Finsupp.mem_support_iff.mpr
  rcases (J.one_le x).eq_or_lt with he | he
  · rw [J.eq_of_unramified he.symm]
    exact Finsupp.mem_support_iff.mp hx
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num) (J.half_le_image he))

theorem half_le_iterate (hi : 1 < e i) (hn : 0 < n) : 1 / 2 ≤ δ (f^[n] i) := by
  induction n, hn using Nat.le_induction with
  | base => exact J.half_le_image hi
  | succ n _ ih =>
    rw [iterate_succ_apply']
    rcases (J.one_le (f^[n] i)).eq_or_lt with he | he
    · rwa [J.eq_of_unramified he.symm]
    · exact J.half_le_image he

/-- The part of the support missed by *all* positive images of ramification
is backward invariant and unramified above it. Surjectivity and finiteness
turn backward invariance into total invariance. -/
private theorem reachable (hi : i ∈ δ.support) :
    ∃ x, 1 < e x ∧ ∃ k : ℕ, 0 < k ∧ f^[k] x = i := by
  let s := {y | y ∈ δ.support ∧ ¬ ∃ x, 1 < e x ∧ ∃ k : ℕ, 0 < k ∧ f^[k] x = y}
  have hs : s.Finite := δ.support.finite_toSet.subset fun _ hy => hy.1
  have he (x : D) (hx : f x ∈ s) : e x = 1 := by
    rcases (J.one_le x).eq_or_lt with h | h
    · exact h.symm
    · exact (hx.2 ⟨x, h, 1, Nat.one_pos, rfl⟩).elim
  have sub : f ⁻¹' s ⊆ s := by
    intro x hx
    refine ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩
    · rw [← J.eq_of_unramified (he x hx)]
      exact Finsupp.mem_support_iff.mp hx.1
    · rintro ⟨y, hy, k, hk, rfl⟩
      exact hx.2 ⟨y, hy, k + 1, Nat.succ_pos _, iterate_succ_apply' f k y⟩
  have eq : f ⁻¹' s = s := by
    apply eq_of_subset_of_ncard_le sub _ hs
    calc
      s.ncard = (f '' (f ⁻¹' s)).ncard := by rw [image_preimage_eq _ J.surjective]
      _ ≤ _ := ncard_image_le (hs.subset sub)
  by_contra hn
  apply J.no_unramified s hs ⟨i, hi, hn⟩ eq
  intro x hx
  exact he x (show x ∈ f ⁻¹' s by rwa [eq])

/-- The exponent is bounded by the size of the support, with no bound on
ramification, fiber size or orbit length as input. -/
theorem exists_ramified_iterate (hi : i ∈ δ.support) :
    ∃ x, 1 < e x ∧ ∃ k : ℕ, 0 < k ∧ k ≤ δ.support.card ∧ f^[k] x = i := by
  obtain ⟨x, hx, k, hk, rfl⟩ := J.reachable hi
  refine ⟨x, hx, ?_⟩
  have h (m : ℕ) (hm : 0 < m) : f^[m] x ∈ (δ.support : Set D) :=
    Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) (J.half_le_iterate hx hm)))
  simpa using shorten δ.support.finite_toSet h hk

theorem half_le_of_pos (hi : 0 < δ i) : 1 / 2 ≤ δ i := by
  obtain ⟨x, hx, k, hk, rfl⟩ := J.reachable (Finsupp.mem_support_iff.mpr hi.ne')
  exact J.half_le_iterate hx hk

theorem support_eq_forwardImages (hn : δ.support.card ≤ n) :
    (δ.support : Set D) = forwardImages f {x | 1 < e x} n := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, k, hk, hle, hxy⟩ := J.exists_ramified_iterate hy
    exact ⟨x, hx, k, hk, hle.trans hn, hxy⟩
  · rintro ⟨x, hx, k, hk, _, rfl⟩
    exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) (J.half_le_iterate hx hk)))

theorem card_support_le {degree : D → ℚ} (hd : ∀ x, 1 ≤ degree x) :
    (δ.support.card : ℚ) ≤ 2 * mass δ degree := by
  rw [mass, Finset.mul_sum]
  calc
    _ = ∑ _x ∈ δ.support, (1 : ℚ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hpos := (J.nonneg x).lt_of_ne (Finsupp.mem_support_iff.mp hx).symm
      have hmul := le_mul_of_one_le_right (J.nonneg x) (hd x)
      linarith [J.half_le_of_pos hpos]

end Jacobian

section Family

variable {T : Type*} {F : T → D → D} {E : T → D → ℕ} {Δ : T → D →₀ ℚ}
  {degree : T → D → ℚ} {M : ℚ}

/-- A common mass bound gives a common cutoff even when the map, the
indices and the degree function all vary with the parameter. -/
theorem uniform_support_eq (J : ∀ t, Jacobian (F t) (E t) (Δ t))
    (hd : ∀ t x, 1 ≤ degree t x) (hM : ∀ t, mass (Δ t) (degree t) ≤ M) (t : T) :
    ((Δ t).support : Set D) = forwardImages (F t) {x | 1 < E t x} ⌊2 * M⌋₊ := by
  apply (J t).support_eq_forwardImages
  exact Nat.le_floor (((J t).card_support_le (hd t)).trans (by linarith [hM t]))

/-- With a common map and a finite set containing every ramification locus,
all supports lie in a single finite set of explicitly bounded size. -/
theorem uniform_forward_images {R : Set D} (hR : R.Finite)
    (hE : ∀ t x, 1 < E t x → x ∈ R) (J : ∀ t, Jacobian f (E t) (Δ t))
    (hd : ∀ t x, 1 ≤ degree t x) (hM : ∀ t, mass (Δ t) (degree t) ≤ M) :
    (⋃ t, ((Δ t).support : Set D)) ⊆ forwardImages f R ⌊2 * M⌋₊ ∧
    (forwardImages f R ⌊2 * M⌋₊).Finite ∧
    (forwardImages f R ⌊2 * M⌋₊).ncard ≤ R.ncard * ⌊2 * M⌋₊ := by
  constructor
  · apply iUnion_subset
    intro t
    rw [uniform_support_eq (F := fun _ => f) J hd hM t]
    rintro y ⟨x, hx, hy⟩
    exact ⟨x, hE t x hx, hy⟩
  · let N := ⌊2 * M⌋₊
    let g : D × ℕ → D := fun p => f^[p.2] p.1
    have hs := hR.prod (finite_Ioc 0 N)
    have sub : forwardImages f R N ⊆ g '' (R ×ˢ Ioc 0 N) := by
      rintro y ⟨x, hx, k, hk, hle, rfl⟩
      exact ⟨(x, k), ⟨hx, hk, hle⟩, rfl⟩
    refine ⟨(hs.image g).subset sub, ?_⟩
    simpa [ncard_prod, N] using (ncard_le_ncard sub (hs.image g)).trans (ncard_image_le hs)

end Family

end TorsionFields.Rigidity.Orbifold
