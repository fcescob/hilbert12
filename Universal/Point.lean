import Universal.ArithmeticWindings
import Universal.GermTransport
import Universal.WindingLoops

/-! Simultaneous analytic realization of the Galois action on every argument
of order dividing n by the power on the argument and one loop, avoiding all
punctures of the infinite family. -/

noncomputable section
namespace TorsionFields
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

include hx in
theorem point_rule (n : ℕ) [NeZero n] (σ : Gal(ℂ/K)) :
    PointRule (algebraMap K ℂ x) n σ.toRingEquiv := by
  obtain ⟨D,hD,h0⟩ := exists_matches x hx n σ
  have hf : (Function.support D).Finite := (finite_active (algebraMap K ℂ x) n).subset
    (fun c h => Classical.byContradiction fun hnot => h (h0 c hnot))
  obtain ⟨γ,hγ⟩ := exists_winds hx hf hD.1
  refine ⟨D,γ,hD,hγ,fun q hq => ⟨hγ.continues hx (NeZero.pos n) ?_,map_F_of_matches x hx hD hq⟩⟩
  rw [pow_right_comm,hq,one_pow]

#print axioms point_rule
end TorsionFields
