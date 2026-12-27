import Research.Geometry.CMExhaustion
import Research.Geometry.UniversalRows
import Research.Geometry.IdelicIndex
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquiv

/-! Wei's field in the transfer formulation. The base is the actual maximal
real subfield, and the cyclotomic condition is imposed before transfer. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField IntermediateField
open scoped Classical

abbrev Plus (K : Type) [Field K] := ↥(maximalRealSubfield K)

abbrev bar (K : Type) [Field K] [NumberField K] [IsCMField K] : IdeleGroup K ≃* IdeleGroup K :=
  ideleCongr ((IsCMField.complexConj K).restrictScalars ℚ)

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]

/-- The extension of idèles induces the transfer under reciprocity. -/
def transfer : IdeleGroup (Plus K) →* Gal(KAb K/K) :=
  (recK K).comp (IdeleGroup.extension (Plus K) K)

/-- Transfer of the subgroup acting trivially on the cyclotomic compositum
of the real subfield. -/
def subgroup : Subgroup Gal(KAb K/K) :=
  (recKOn (fullCyclotomic_le_KAb (Plus K))).ker.map (transfer K)

def field : IntermediateField K ℂ := lift (F := KAb K) (fixedField (subgroup K))

/-- Compositum with the maximal abelian extension of the real subfield. -/
def realAbelian : IntermediateField K ℂ := adjoin K (KAb (Plus K) : Set ℂ)

end TorsionFields.Geometry.Wei
