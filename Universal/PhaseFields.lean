import Universal.GroundUnits
import Universal.GroundExtension
import Universal.Joint

/-! Auxiliary fields for conductor descent. The larger one contains the chosen
radicals; the smaller abelian one only has the periods and the cyclotomic motion. -/
noncomputable section
namespace TorsionFields.Ground
open IntermediateField NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [Algebra K ℂ] (x : K) {k : ℕ} (p : Block k)

def radicalField : IntermediateField K ℂ :=
  adjoin K (insert (principal p.m) (Set.range (p.root (algebraMap K ℂ x) 1)))

def periodField : IntermediateField K ℂ :=
  adjoin K (insert (principal p.m) (Set.range (p.R (algebraMap K ℂ x) 1)))

lemma holds_radical : Holds x p (radicalField x p) :=
  ⟨subset_adjoin K _ (Set.mem_insert _ _), fun i => subset_adjoin K _ (.inr ⟨i,rfl⟩)⟩

lemma period_le_radical : periodField x p ≤ radicalField x p := by
  refine adjoin_le_iff.mpr ?_
  rintro _ (rfl | ⟨i,rfl⟩)
  · exact (holds_radical x p).1
  · exact (radicalField x p).prod_mem fun j _ =>
      (radicalField x p).pow_mem ((holds_radical x p).2 j) (i * j⁻¹.val).val

lemma zeta_mem_period : principal p.m ∈ periodField x p := subset_adjoin K _ (Set.mem_insert _ _)
lemma R_mem_period (a : ZMod p.m) : p.R (algebraMap K ℂ x) 1 a ∈ periodField x p :=
  subset_adjoin K _ (.inr ⟨a,rfl⟩)

/-- The good-prime statement needed for the conductor of the abelian layer. -/
def Unramified [NumberField K] (E : IntermediateField K ℂ) (P : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 E), Q.IsPrime → Q.comap (algebraMap (𝓞 K) (𝓞 E)) = P →
    Q.ramificationIdx (𝓞 K) = 1

end TorsionFields.Ground
