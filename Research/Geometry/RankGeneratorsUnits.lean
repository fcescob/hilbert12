import Research.Geometry.RankData
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units

noncomputable section
namespace TorsionFields.Geometry.RankTest

open PadicInt

/-- Principal units, with the subspace topology from the group of integral units. -/
def U (p : ℕ) [Fact p.Prime] : Subgroup ℤ_[p]ˣ :=
  ((toZMod : ℤ_[p] →+* ZMod p).toMonoidHom.comp (Units.coeHom _)).ker

variable {p : ℕ} [Fact p.Prime]

theorem mem_U_iff {u : ℤ_[p]ˣ} : u ∈ U p ↔ (p : ℤ_[p]) ∣ u.val - 1 := by
  change toZMod u.val = 1 ↔ _
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod,
    RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

theorem U.principal (u : U p) : (p : ℤ_[p]) ∣ u.val.val - 1 :=
  mem_U_iff.mp u.property

theorem U.continuous_val : Continuous (fun u : U p => u.val.val) :=
  Units.continuous_val.comp continuous_subtype_val

instance U.compactSpace : CompactSpace (U p) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have h : (U p : Set ℤ_[p]ˣ) = {u | ‖u.val - 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ))} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_U_iff, norm_le_pow_iff_mem_span_pow,
      pow_one, Ideal.mem_span_singleton]
  rw [h]
  exact isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const

end TorsionFields.Geometry.RankTest
