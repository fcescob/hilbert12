import Universal.Specialization
import Universal.LocalFrobenius

/-! Section 9. The concrete order-five specialization. -/
noncomputable section
namespace TorsionFields.Five
open IntermediateField NumberField Polynomial
open scoped Classical

def s : ℂ := ↑(Real.sqrt 3)
def K : IntermediateField ℚ ℂ := ℚ⟮s⟯
lemma s_sq : s^2 = 3 := by
  rw [s,← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num
lemma s_int : IsIntegral ℚ s := IsIntegral.of_pow (n := 2) (by decide)
  (by rw [s_sq]; simpa using isIntegral_natCast (R := ℚ) (B := ℂ) 3)
instance : NumberField K := by
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional s_int
  exact NumberField.of_module_finite ℚ _

def sqrtThree : K := ⟨s,mem_adjoin_simple_self ℚ s⟩
def x : K := 2 * 16384 * 37 / (700002 * sqrtThree + 37)
def X₀ := algebraMap K ℂ x
def u : K := 700002 + 37 * sqrtThree / 3
def p : ℕ := 490002801373
def block : Block 5 where
  m := 3
  lo := by decide
  hi := by decide
  num i j := if i.val = 1 ∧ j.val = 1 then 2 else 0
  budget := by decide

def A := block.C X₀ 1
def w := (u : ℂ) * (3*A-1)
def L : IntermediateField K ℂ := K⟮w⟯
def cubic : Polynomial ℚ := (X : Polynomial ℚ)^3 - C (3*(p:ℚ)) * X - C (2*700002*(p:ℚ))

def shifted (j : ZMod 3) : ℂ :=
  (1 + principal 3 ^ j.val * block.R X₀ 1 1 + principal 3 ^ (2*j.val) * block.R X₀ 1 2) / 3

def rootAt (j : ZMod 3) : ℂ := (u : ℂ) * (3*shifted j-1)

end TorsionFields.Five
