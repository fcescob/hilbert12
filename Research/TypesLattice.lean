import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Span.Basic

/-! Integral characters of a finite set with a free involution. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open scoped Classical
open Finset Function

variable {Ω : Type*} {c : Ω → Ω} {Φ : Set Ω} {n : Ω → ℤ}

/-- A CM type chooses one member of each conjugate pair. -/
def IsHalf (c : Ω → Ω) (Φ : Set Ω) : Prop := ∀ x, c x ∈ Φ ↔ x ∉ Φ

def indicator (Φ : Set Ω) : Ω → ℤ := fun x => if x ∈ Φ then 1 else 0

def typeVectors (c : Ω → Ω) : Set (Ω → ℤ) :=
  {n | ∃ Φ, IsHalf c Φ ∧ n = indicator Φ}

def PairSums (c : Ω → Ω) (n : Ω → ℤ) : Prop := ∃ w : ℤ, ∀ x, n x + n (c x) = w

theorem exists_half [Finite Ω] (hc : Involutive c) (hf : ∀ x, c x ≠ x) :
    ∃ Φ, IsHalf c Φ := by
  let _ := Fintype.ofFinite Ω
  let e := Fintype.equivFin Ω
  refine ⟨{x | e x < e (c x)}, fun x => ?_⟩
  change e (c x) < e (c (c x)) ↔ ¬e x < e (c x)
  rw [hc x, not_lt, lt_iff_le_and_ne]
  exact and_iff_left (e.injective.ne (hf x))

theorem IsHalf.free (hΦ : IsHalf c Φ) (x : Ω) : c x ≠ x := by
  intro h
  have h' := hΦ x
  rw [h] at h'
  exact iff_not_self h'

theorem IsHalf.compl (hΦ : IsHalf c Φ) : IsHalf c Φᶜ := fun x => not_congr (hΦ x)

theorem IsHalf.pair (hΦ : IsHalf c Φ) (x : Ω) :
    indicator Φ x + indicator Φ (c x) = 1 := by
  by_cases hx : x ∈ Φ <;> simp [indicator, hΦ x, hx]

theorem pairSums_of_mem_span (hn : n ∈ Submodule.span ℤ (typeVectors c)) : PairSums c n := by
  induction hn using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, hΦ, rfl⟩ := h
    exact ⟨1, hΦ.pair⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, fun x => by simp only [Pi.add_apply, add_add_add_comm (a x), hu, hv]⟩
  | smul k a _ ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨k • u, fun x => by rw [Pi.smul_apply, Pi.smul_apply, ← smul_add, hu]⟩

private theorem flip (hc : Involutive c) (hΦ : IsHalf c Φ) (x : Ω) (hx : x ∉ Φ) :
    IsHalf c (insert x (Φ \ {c x})) ∧
      indicator (insert x (Φ \ {c x})) - indicator Φ = indicator {x} - indicator {c x} := by
  have hcx := (hΦ x).mpr hx
  have hne := hΦ.free x
  constructor
  · intro y
    by_cases h : y = x
    · subst y; simp [hne]
    by_cases h' : y = c x
    · subst y; simp [hc x, hne]
    simp [hc.eq_iff, hc x, h, h', hΦ y]
  · funext y
    by_cases h : y = x
    · subst y; simp [indicator, hx, hne.symm]
    by_cases h' : y = c x
    · subst y; simp [indicator, hne, hcx]
    simp [indicator, h, h']

/-- An elementary integral pair difference is a difference of two types. -/
theorem pairDifference_mem (hc : Involutive c) (hΦ : IsHalf c Φ) (x : Ω) :
    indicator {x} - indicator {c x} ∈ Submodule.span ℤ (typeVectors c) := by
  obtain ⟨Ψ, hΨ, hx⟩ : ∃ Ψ, IsHalf c Ψ ∧ x ∉ Ψ := by
    by_cases h : x ∈ Φ
    · exact ⟨Φᶜ, hΦ.compl, not_not.mpr h⟩
    · exact ⟨Φ, hΦ, h⟩
  obtain ⟨h, he⟩ := flip hc hΨ x hx
  rw [← he]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, h, rfl⟩)
    (Submodule.subset_span ⟨_, hΨ, rfl⟩)

/-- The anti-invariant remainder has integral coefficients, with no division by two. -/
theorem pair_decomposition (hΦ : IsHalf c Φ) {w : ℤ} (hn : ∀ x, n x + n (c x) = w) :
    ∃ a : Ω → ℤ, n = w • indicator Φ + (a - a ∘ c) := by
  refine ⟨fun x => if x ∈ Φ then 0 else n x, ?_⟩
  funext x
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ Φ
  · simp [indicator, hΦ x, hx, ← hn x]
  · simp [indicator, hΦ x, hx]

private theorem anti_expansion [Fintype Ω] (hc : Involutive c) (a : Ω → ℤ) :
    a - a ∘ c = ∑ x, a x • (indicator {x} - indicator {c x}) := by
  funext y
  have h : ∀ x, y = c x ↔ c y = x := fun _ => hc.eq_iff.symm
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simp [indicator, h, mul_sub, sum_sub_distrib]

/-- Equality of integer lattices, not only of their rational spans. -/
theorem mem_span_iff [Finite Ω] (hc : Involutive c) (hf : ∀ x, c x ≠ x) :
    n ∈ Submodule.span ℤ (typeVectors c) ↔ PairSums c n := by
  refine ⟨pairSums_of_mem_span, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨Φ, hΦ⟩ := exists_half hc hf
  obtain ⟨a, ha⟩ := pair_decomposition hΦ hw
  let _ := Fintype.ofFinite Ω
  rw [ha, anti_expansion hc]
  exact Submodule.add_mem _ (Submodule.smul_mem _ w (Submodule.subset_span ⟨_, hΦ, rfl⟩))
    (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (pairDifference_mem hc hΦ x))

section Characters
variable [Fintype Ω] {A : Type*} [CommGroup A]

/-- Evaluation of an integral character at a split torus point. -/
def character (z : Ω → A) (n : Ω → ℤ) : A := ∏ x, z x ^ n x

def typeProduct (Φ : Set Ω) (z : Ω → A) : A := ∏ x ∈ univ.filter (· ∈ Φ), z x

theorem character_indicator (z : Ω → A) (Φ : Set Ω) :
    character z (indicator Φ) = typeProduct Φ z := by
  rw [typeProduct, prod_filter, character]
  exact prod_congr rfl fun x _ => by by_cases hx : x ∈ Φ <;> simp [indicator, hx]

theorem character_add (z : Ω → A) (a b : Ω → ℤ) :
    character z (a + b) = character z a * character z b := by
  simp only [character, Pi.add_apply, zpow_add, prod_mul_distrib]

theorem character_sub (z : Ω → A) (a b : Ω → ℤ) :
    character z (a - b) = character z a / character z b := by
  simp only [character, Pi.sub_apply, zpow_sub, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib]

theorem character_smul (z : Ω → A) (k : ℤ) (a : Ω → ℤ) :
    character z (k • a) = character z a ^ k := by
  rw [character, character, ← prod_zpow]
  exact prod_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

/-- Vanishing on a family of monomials is equivalent to vanishing on its integral span. -/
theorem character_span_iff (z : Ω → A) (S : Set (Ω → ℤ)) :
    (∀ n ∈ Submodule.span ℤ S, character z n = 1) ↔ ∀ n ∈ S, character z n = 1 := by
  refine ⟨fun h _ hn => h _ (Submodule.subset_span hn), fun h n hn => ?_⟩
  induction hn using Submodule.span_induction with
  | mem _ hm => exact h _ hm
  | zero => simp [character]
  | add _ _ _ _ ha hb => rw [character_add, ha, hb, one_mul]
  | smul _ _ _ ha => rw [character_smul, ha, one_zpow]

theorem character_of_pair_eq (hc : Involutive c) (hΦ : IsHalf c Φ)
    {z : Ω → A} (hz : ∀ x, z x = z (c x)) {w : ℤ} (hn : ∀ x, n x + n (c x) = w) :
    character z n = typeProduct Φ z ^ w := by
  obtain ⟨a, ha⟩ := pair_decomposition hΦ hn
  have he : character z a = character z (a ∘ c) := by
    refine Fintype.prod_equiv (Involutive.toPerm c hc) _ _ fun x => ?_
    change z x ^ a x = z (c x) ^ a (c (c x))
    rw [hc x, hz x]
  rw [ha, character_add, character_smul, character_indicator, character_sub, he, div_self', mul_one]

/-- The common kernel has equal coordinates on each pair and one norm-one equation.
This holds in every commutative group, including those with torsion. -/
theorem common_kernel_iff (hc : Involutive c) (hΦ : IsHalf c Φ) (z : Ω → A) :
    (∀ Ψ, IsHalf c Ψ → typeProduct Ψ z = 1) ↔
      (∀ x, z x = z (c x)) ∧ typeProduct Φ z = 1 := by
  constructor
  · intro h
    refine ⟨fun x => ?_, h Φ hΦ⟩
    have hs : ∀ a ∈ Submodule.span ℤ (typeVectors c), character z a = 1 := by
      apply (character_span_iff z _).mpr
      rintro _ ⟨Ψ, hΨ, rfl⟩
      rw [character_indicator, h Ψ hΨ]
    have hd := hs _ (pairDifference_mem hc hΦ x)
    have hsingle (y : Ω) : character z (indicator {y}) = z y := by
      rw [character_indicator, typeProduct, prod_filter]
      simp
    rwa [character_sub, hsingle, hsingle, div_eq_one] at hd
  · rintro ⟨hz, hp⟩ Ψ hΨ
    rw [← character_indicator, character_of_pair_eq hc hΦ hz hΨ.pair, hp, one_zpow]

theorem pair_kernel_iff (hc : Involutive c) (hΦ : IsHalf c Φ) (z : Ω → A) :
    (∀ n, PairSums c n → character z n = 1) ↔
      (∀ x, z x = z (c x)) ∧ typeProduct Φ z = 1 := by
  rw [← common_kernel_iff hc hΦ]
  simp_rw [← mem_span_iff hc hΦ.free]
  rw [character_span_iff]
  constructor
  · intro h Ψ hΨ
    rw [← character_indicator]
    exact h _ ⟨Ψ, hΨ, rfl⟩
  · rintro h _ ⟨Ψ, hΨ, rfl⟩
    rw [character_indicator, h Ψ hΨ]

end Characters
end TorsionFields.Rigidity.CM
