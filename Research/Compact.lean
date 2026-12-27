import Research.Semigroup
import Research.TraceActions
import Mathlib.Topology.Instances.ZMod
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A single continuous extension of the integer samples to the product of
prime-square rings. Multiplication by the faithful semigroup of trace and Artin
operators implements the corresponding operation on every integer at once. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet IsMulCommutative
open Finset IntermediateField
variable (C : Code)

abbrev Residues := ∀ i, ZMod (C.prime i ^ 2)

def onResidues (X : ℂ) (t : C.Residues) : ℂ := ∑' i, C.term i X (t i).val

lemma term_at_residue (i : ℕ) (X : ℂ) (a : ZMod (C.prime i ^ 2)) :
    C.term i X a.val = (scale i (C.packet i) : ℂ) * ∑ z : (C.packet i).Tag,
      if a = C.residue i z then (C.packet i).value X z else 0 := by
  unfold term
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => ?_)
  rw [kernel_hit _ (pow_pos (C.isPrime i).pos _),ite_mul,one_mul,zero_mul]
  refine if_congr ?_ rfl rfl
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]

theorem onResidues_nat (X : ℂ) (n : ℕ) : C.onResidues X (n : C.Residues) = C.wave X n := by
  refine tsum_congr fun i => ?_
  rw [term_at_residue,Pi.natCast_apply,term]
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => ?_)
  rw [kernel_hit _ (pow_pos (C.isPrime i).pos _),ite_mul,one_mul,zero_mul]
  exact if_congr (ZMod.natCast_eq_natCast_iff ..) rfl rfl

theorem continuous_onResidues {X : ℂ} (hx : ‖X‖ < 1) : Continuous (C.onResidues X) := by
  have hs : Summable (fun i : ℕ => 3 * (1 / 2 : ℝ) ^ (i + 1)) := by
    simp_rw [pow_succ]
    exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right _).mul_left _
  refine continuous_tsum (fun i => ?_) hs fun i a => ?_
  · exact (continuous_of_discreteTopology (f := fun z : ZMod (C.prime i ^ 2) =>
      C.term i X z.val)).comp (continuous_apply i)
  · simpa only [Complex.natCast_im,abs_zero,mul_zero,Real.exp_zero,mul_one] using
      C.term_bound i hx (↑(a i).val)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K} (hx : Good x)

private lemma scaled_hit (s : Step K) (n i : ℕ) (a : (C.packet i).Tag) :
    C.stepSquareTuple hx s i * n = C.residue i (C.rotations hx.2.1 s.lift i * a) ↔
    C.Survives hx.2.1 s.target i ∧ C.Hit n i a := by
  let p := C.prime i
  let : Fact p.Prime := ⟨C.isPrime i⟩
  let z := C.rotations hx.2.1 s.lift i
  let b := (C.stepSquareTuple hx s i).val
  have eb : (b : ZMod (C.prime i ^ 2)) = C.stepSquareTuple hx s i := ZMod.natCast_zmod_val _
  rw [← eb,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  change C.Hit (b*n) i (z*a) ↔ _
  by_cases hk : C.Survives hx.2.1 s.target i
  · have hb : (b : ZMod (C.prime i)) = (C.encode i z).val := by
      have he := C.stepSquareTuple_reduce hx s i
      rw [← eb,map_natCast,stepTuple,ite_eq_left hk] at he
      exact he
    rw [and_iff_right hk]
    by_cases hn : C.prime i ∣ n
    · obtain ⟨u,rfl⟩ := hn
      rw [mul_left_comm,C.hit_at_multiple,C.hit_at_multiple,Nat.cast_mul,hb,map_mul,Units.val_mul]
      exact ⟨mul_left_cancel₀ (C.encode i z).ne_zero,congrArg (_ * ·)⟩
    · apply iff_of_false _ (fun h => hn (C.hit_order h).1)
      intro h
      have he := ((C.isPrime i).dvd_mul.mp (C.hit_order h).1).resolve_right hn
      exact (C.encode i z).ne_zero (hb.symm.trans ((ZMod.natCast_eq_zero_iff b _).mpr he))
  · have hb : C.stepSquareTuple hx s i = 0 := by
      rw [stepSquareTuple,stepTuple,ite_eq_right hk,ZMod.val_zero,Nat.cast_zero,
        zero_pow (C.isPrime i).ne_zero]
    have hd := (ZMod.natCast_eq_zero_iff b _).mp (eb.trans hb)
    exact iff_of_false (fun h => (C.hit_order h).2 (dvd_mul_of_dvd_left hd _)) (fun h => hk h.1)

/-- The arithmetic action is simultaneous on the full integer line. An arbitrary
profinite input may have transcendental value; no Galois action on that limit is used. -/
theorem onResidues_action (s : Step K) (n : ℕ) :
    C.onResidues (algebraMap K ℂ x) (C.stepSquareTuple hx s * (n : C.Residues)) =
      s.act (C.wave (algebraMap K ℂ x) n) := by
  let X := algebraMap K ℂ x
  let z := C.rotations hx.2.1 s.lift
  let keep := C.Survives hx.2.1 s.target
  have hi (i : ℕ) : C.term i X ((C.stepSquareTuple hx s * (n : C.Residues)) i).val =
      (scale i (C.packet i) : ℂ) * ∑ a : (C.packet i).Tag,
        if keep i ∧ C.Hit n i a then (C.packet i).value X (z i * a) else 0 := by
    rw [term_at_residue,Pi.mul_apply,Pi.natCast_apply]
    symm
    refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft (z i)) _ _ fun a => ?_)
    exact if_congr (C.scaled_hit hx s n i a).symm rfl rfl
  rw [Step.act,projected,← s.lift_spec,AlgEquiv.restrictNormal_apply,C.map_trace_wave hx.2.1,
    onResidues,tsum_eq_sum (s := (C.factors n).filter keep)]
  · refine sum_congr rfl fun i h => (hi i).trans (congrArg (_ * ·) (sum_congr rfl fun a _ => ?_))
    exact if_congr (and_iff_right (mem_filter.mp h).2) rfl rfl
  · intro i h
    rw [hi,sum_eq_zero,mul_zero]
    exact fun _ _ => ite_eq_right fun e => h (mem_filter.mpr ⟨C.hit_mem e.2,e.1⟩)

#print axioms onResidues_action
end TorsionFields.RayWave.Code
