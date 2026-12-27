import Research.Geometry.BlockTest
import Research.Geometry.ControlInduction

/-! Passage from the orbitwise tests, with their uniformity in the point,
to the finite abelian factor in the classification. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry IntermediateField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The arithmetic comparison can be raised to a fixed power before
passing to the limit. The level is unchanged. -/
def MovingIdeals.pow {u : IdeleGroup K} (M : MovingIdeals u) (e : ℕ) : MovingIdeals (u ^ e) where
  a n := M.a n ^ e
  α n := M.α n ^ e
  avoids n v hv h := M.avoids n v hv (v.isPrime.le_of_pow_le h)
  congruent n := by
    rw [map_pow,map_pow,← div_pow,← div_pow]
    exact Subgroup.pow_mem _ (M.congruent n) _

namespace Model
variable [Algebra K ℂ] (Y : Model K) {S : Set (Row K)}

lemma fixes_of_blockTest {ℓ : Place ℚ} {e : ℕ}
    (h : ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.BlockTest S ℓ e P)
    (u : IdeleGroup K) (hu : u ∈ blockKernel S ℓ) : Fixes (recK K (u ^ e)) Y.finiteField := by
  obtain ⟨M⟩ := movingIdeals_nonempty u
  exact (Y.fixes_iff_eventually_act (M.pow e)).mpr fun P _ ho => h P ho u hu M

lemma Controlled.cofinite_fixing {Y : Model K} (h : Y.Controlled S Set.univ) :
    ∀ᶠ ℓ : Place ℚ in cofinite, ∀ u ∈ blockKernel S ℓ, Fixes (recK K u) Y.finiteField := by
  filter_upwards [h.2] with ℓ hl u hu
  simpa only [pow_one] using Y.fixes_of_blockTest (fun P => hl P trivial) u hu

theorem Controlled.finiteOver {Y : Model K} (h : Y.Controlled S Set.univ)
    (hs : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) : FiniteOver Y.finiteField (rowFields S) := by
  refine (finiteOver_rowFields_iff_finite_blockKernel Y.finiteField_le_KAb hs).mpr ⟨?_,?_⟩
  · intro ℓ
    obtain ⟨e,he,hf⟩ := h.1 ℓ
    apply blockKernel_finite_map_of_pow_eq_one _ _ _ he
    intro u hu
    rw [← map_pow,recKOn_eq_one_iff]
    exact Y.fixes_of_blockTest (fun P => hf P trivial) u hu
  · filter_upwards [h.cofinite_fixing] with ℓ hl
    rw [Subgroup.map_eq_bot_iff]
    exact fun u hu => (recKOn_eq_one_iff _ _).mpr (hl u hu)

lemma ClosedSubsystem.admitted_le (j : Y.ClosedSubsystem) (d : ℕ) :
    j.model.admitted d ⊆ Y.admitted d := fun _ h => ⟨h.1,h.2.trans j.finiteField_le⟩

lemma Controlled.enlarge {Y : Model K} {W : Set (Y.Pt ℂ)} (h : Y.Controlled S W)
    {T : Set (Row K)} (hst : S ⊆ T) : Y.Controlled T W := by
  have sub (ℓ : Place ℚ) : blockKernel T ℓ ≤ blockKernel S ℓ :=
    fun _ hu => ⟨⟨hu.1.1,fun B hb => hu.1.2 B (hst hb)⟩,hu.2⟩
  constructor
  · intro ℓ
    obtain ⟨e,he,hf⟩ := h.1 ℓ
    exact ⟨e,he,fun P hp ho u hu => hf P hp ho u (sub _ hu)⟩
  · exact h.2.mono fun _ hl P hp ho u hu => hl P hp ho u (sub _ hu)

/-- The terminal image controls the exceptional-prime exponents. The top
model need only pass the unpowered test away from a finite set. -/
theorem classified_of_stable_control [IsProper Y.π] {d : ℕ}
    (hc : Y.stableSubsystem.model.Controlled S Set.univ) (hs : S.Nonempty)
    (ha : ∀ B ∈ S, Allowed d B) (hl : rowFields S ≤ Y.stableSubsystem.model.finiteField)
    (hoff : ∀ᶠ ℓ in cofinite, ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.BlockTest S ℓ 1 P) :
    Classified d Y.finiteField := by
  have hb : ∀ B ∈ S, B = Set.univ ∨ HalfRow B := fun B h => (ha B h).imp_right And.left
  refine (classified_iff_bounds Y.finiteField_le_KAb).mpr
    ⟨S,hs,ha,hl.trans Y.stableSubsystem.finiteField_le,?_⟩
  apply (Y.finiteOver_iff_cofinite_fixing hb (hc.finiteOver hb)).mpr
  filter_upwards [hoff] with ℓ h u hu M P hp
  simpa only [pow_one] using h P hp u hu M

#print axioms fixes_of_blockTest
#print axioms Controlled.finiteOver
#print axioms classified_of_stable_control
end Model
end TorsionFields.Geometry
