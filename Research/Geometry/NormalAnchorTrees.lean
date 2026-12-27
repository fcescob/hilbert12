import Research.Geometry.NormalPoint

/-! Density of the inverse prime trees is tested on the normalized `K`-scheme. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)

/-- The inverse tree of every prime operator meets each nonempty open. -/
def DensePrimeTrees (b : Y.NormalPoint x) : Prop :=
  ∀ (v : Place K) (V : (Y.normalComponent x).Opens), [Nonempty V] →
    ∃ (n : ℕ) (q : Y.NormalPoint x), Y.normalAct fix (primeId v ^ n) q = b ∧
      q.val (closedPoint ℂ) ∈ V

end TorsionFields.Geometry.Model
