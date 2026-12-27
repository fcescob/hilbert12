import Research.TypesOrbits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Int.Cast.Lemmas

/-! From the logarithmic hyperplane to simultaneous integral pair equations. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open Finset Function
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : Ω → ℤ}

/-- The sum-zero hyperplane counts all embeddings individually, including real ones. -/
def logPlane (R : Type*) [CommRing R] (c : Ω → Ω) : Set (Ω → R) :=
  {v | (∀ x, v (c x) = v x) ∧ ∑ x, v x = 0}

def logPairing {R : Type*} [CommRing R] (n : Ω → ℤ) (v : Ω → R) : R :=
  ∑ x, (n x : R) * v x

/-- Orthogonality to the logarithmic hyperplane is precisely the pair equation.
Fixed points are allowed: their test vectors have a double entry. -/
theorem pairSums_iff_orthogonal (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    {c : Ω → Ω} (hc : Involutive c) :
    PairSums c n ↔ ∀ v ∈ logPlane R c, logPairing n v = 0 := by
  constructor
  · rintro ⟨w, hw⟩ v ⟨hv, hs⟩
    have he : ∑ x, (n (c x) : R) * v x = logPairing n v := by
      refine Fintype.sum_equiv (Involutive.toPerm c hc) _ _ fun x => ?_
      change (n (c x) : R) * v x = (n (c x) : R) * v (c x)
      rw [hv]
    have hz : (2 : R) * logPairing n v = 0 := calc
      _ = logPairing n v + ∑ x, (n (c x) : R) * v x := by rw [he, two_mul]
      _ = ∑ x, ((n x + n (c x) : ℤ) : R) * v x := by
        simp only [logPairing, ← sum_add_distrib, Int.cast_add, add_mul]
      _ = 0 := by simp only [hw, ← mul_sum, hs, mul_zero]
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
  · intro h
    by_cases hΩ : Nonempty Ω
    · obtain ⟨x₀⟩ := hΩ
      let a (x y : Ω) : R := (if y = x then 1 else 0) + (if y = c x then 1 else 0)
      have ha (x y : Ω) : a x (c y) = a x y := by
        unfold a
        rw [hc.eq_iff, hc.eq_iff, hc x, add_comm]
      have hs (x : Ω) : ∑ y, a x y = 1 + 1 := by simp [a, sum_add_distrib]
      refine ⟨n x₀ + n (c x₀), fun x => ?_⟩
      have hz := h (a x - a x₀) ⟨fun y => by simp only [Pi.sub_apply, ha], by
        simp only [Pi.sub_apply, sum_sub_distrib, hs, sub_self]⟩
      apply Int.cast_injective (α := R)
      simpa [logPairing, a, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sub_eq_zero] using hz
    · exact ⟨0, fun x => (hΩ ⟨x⟩).elim⟩

variable {R : Type*} [CommRing R] {L : Set (Ω → R)}

private theorem orthogonal_span_iff :
    (∀ v ∈ Submodule.span R L, logPairing n v = 0) ↔ ∀ v ∈ L, logPairing n v = 0 := by
  refine ⟨fun h _ hv => h _ (Submodule.subset_span hv), fun h v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem _ hv => exact h _ hv
  | zero => simp [logPairing]
  | add v u _ _ hv hu =>
    unfold logPairing at hv hu ⊢
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hv, hu, add_zero]
  | smul k v _ hv =>
    calc
      _ = k * logPairing n v := by
        rw [logPairing, logPairing, mul_sum]
        exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      _ = 0 := by rw [hv, mul_zero]

/-- Supplying Dirichlet's span statement for the logarithms `L` suffices. The resulting
weights are integral, and testing all translates accounts for every conjugation. -/
theorem allPairSums_iff_log_equations [IsDomain R] [CharZero R]
    {G : Type*} [Group G] [MulAction G Ω] {c : G} (hc : c * c = 1)
    (hL : ∀ v, v ∈ Submodule.span R L ↔ v ∈ logPlane R (c • ·)) :
    AllPairSums c n ↔ ∀ (g : G) v, v ∈ L → logPairing (fun x => n (g • x)) v = 0 := by
  have hi : Involutive (fun x : Ω => c • x) := fun x => by simp only [← mul_smul, hc, one_smul]
  apply forall_congr'
  intro g
  rw [← orthogonal_span_iff]
  simp_rw [hL]
  rw [← pairSums_iff_orthogonal R hi]
  have he (x : Ω) : MulAut.conj g c • g • x = g • c • x := by
    rw [MulAut.conj_apply, mul_smul, inv_smul_smul, mul_smul]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun x => by simpa only [he] using hw (g • x)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (MulAction.toPerm g : Equiv.Perm Ω).surjective x
    change n (g • y) + n (MulAut.conj g c • g • y) = w
    rw [he]
    exact hw y

end TorsionFields.Rigidity.CM
