import Research.Geometry.TangentMatrixChange
import Research.Geometry.PrincipalWeights

/-! Moving ideals which eventually fix a point eventually belong to every
specified prime-to-level restriction of its return characters. -/
namespace TorsionFields.Geometry
open Hilbert12 Filter Rigidity.CM
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] {u : IdeleGroup K}

lemma MovingIdeals.eventually_mem_restrictAway [Algebra K D] {Y : Model K} {Z : Y.Pt D}
    (M : MovingIdeals u) (χ : Y.returnSubmonoid Z →* Dˣ) (m : Modulus K)
    (h : ∀ᶠ n in atTop, Y.act (M.a n) Z = Z) :
    ∀ᶠ n in atTop, M.a n ∈ ((IdealCharacter.ofSubmonoid χ).restrictAway m).domain := by
  filter_upwards [h, M.eventually_label m] with n hn hm
  obtain ⟨a, ha, -⟩ := hm
  exact ⟨hn, ha.symm ▸ (show (awayId a).val ∈ PrimeTo m from a.property)⟩

lemma IdealCharacter.WeightLaw.eventually_moving_ratio [NumberField D]
    {χ : IdealCharacter K D} {j : Emb K → K →ₐ[ℚ] D} {B : Row K} {b : ℕ}
    (h : χ.WeightLaw j b ((b : ℤ) • indicator B)) (M : MovingIdeals u)
    (hdom : ∀ᶠ n in atTop, M.a n ∈ χ.domain) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, (χ.value (M.a n) / χ.value (M.a k)) ^ b =
      principalWeight j (indicator B) (M.α n / M.α k) ^ b := by
  filter_upwards [hdom] with k hk
  filter_upwards [hdom] with n hn
  rw [h _ hn _ hk _ (M.principalRatio u n k), IdealCharacter.principalWeight_zsmul]

#print axioms MovingIdeals.eventually_mem_restrictAway
#print axioms IdealCharacter.WeightLaw.eventually_moving_ratio
end TorsionFields.Geometry
