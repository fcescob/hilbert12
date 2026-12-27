import Research.Geometry.LocalProductsCriterion
import Research.Geometry.UniversalRows

/-! Local directions and the relations they must satisfy to extend through
the idèle class group with coefficients of prime exponent. -/
noncomputable section
namespace TorsionFields.Geometry.Missing
open NumberField

abbrev C (t : ℕ) := Multiplicative (ZMod t)
abbrev V (t n : ℕ) := Fin n → C t

abbrev U (K : Type) [Field K] [NumberField K] : Subgroup (IdeleGroup K) :=
  IdeleGroup.integralAtFinitePlaces

def relations (G : Type) [CommGroup G] (P : Subgroup G) (t : ℕ) : Subgroup G :=
  P ⊔ (powMonoidHom (α := G) t).range

def losses (K : Type) [Field K] [NumberField K] (t : ℕ) : Subgroup (U K) :=
  (relations (IdeleGroup K) (IdeleGroup.principalSubgroup K) t).subgroupOf (U K)

/-- A continuous quotient of the single rational block that still detects
the common kernel of all allowed rows. -/
def Direction (K : Type) [Field K] [NumberField K] (t : ℕ) (v : Place ℚ) : Prop :=
  ∃ χ : IdeleGroup K →* C t, IsOpen (χ.ker : Set (IdeleGroup K)) ∧
    (∀ u, component K v u = 1 → χ u = 1) ∧
    ∀ z : C t, ∃ u ∈ blockKernel (allRows K) v, χ u = z

end TorsionFields.Geometry.Missing
