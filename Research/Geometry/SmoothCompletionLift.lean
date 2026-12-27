import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! Extending algebra maps to completions and recognizing the identity there. -/
namespace TorsionFields.Geometry.Disk
open AdicCompletion

variable {P A B : Type*} [CommRing P] [CommRing A] [CommRing B]

/-- A map carrying `I` into `J` extends to the `I`-adic completion when the target
is `J`-adically complete. The extension respects the original scalar action. -/
theorem exists_completionLift [Algebra P A] [Algebra P B]
    (I : Ideal A) (J : Ideal B) [IsAdicComplete J B]
    (f : A →ₐ[P] B) (hf : I.map f ≤ J) :
    ∃ g : AdicCompletion I A →ₐ[P] B, ∀ a, g (algebraMap A _ a) = f a := by
  have hpow (n : ℕ) {a : A} (ha : a ∈ I ^ n) : f a ∈ J ^ n := by
    have h := Ideal.mem_map_of_mem f ha
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hf n h
  let q (n : ℕ) := Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ P (J ^ n)).comp f)
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hpow n h))
  let F (n : ℕ) := (q n).comp ((evalₐ I n).restrictScalars P)
  have hF {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn)).comp (F n) = F m := by
    apply AlgHom.ext
    intro x
    refine AdicCompletion.induction_on I A (p := fun y =>
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (F n y) = F m y) x (fun u => ?_)
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
      (q n (evalₐ I n (mk I A u))) = q m (evalₐ I m (mk I A u))
    rw [evalₐ_mk, evalₐ_mk]
    change Ideal.Quotient.mk (J ^ m) (f (u.val n)) = Ideal.Quotient.mk (J ^ m) (f (u.val m))
    symm
    rw [Ideal.Quotient.eq, ← map_sub]
    apply hpow
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using u.property hmn
  refine ⟨IsAdicComplete.liftAlgHom J F hF, fun a => ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := J)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftAlgHom]
  change q n (evalₐ I n (of I A a)) = _
  rw [evalₐ_of]
  rfl

/-- Every endomorphism fixing the original ring is the identity: the powers of the
extended ideal are exactly the kernels of the projections to finite order. -/
theorem completion_end_eq_id (I : Ideal A) (hI : I.FG)
    (f : AdicCompletion I A →+* AdicCompletion I A)
    (hf : ∀ a, f (algebraMap A _ a) = algebraMap A _ a) (x : AdicCompletion I A) :
    f x = x := by
  let j := algebraMap A (AdicCompletion I A)
  have hc : f.comp j = j := RingHom.ext hf
  have hmap (n : ℕ) : ((I ^ n).map j).map f = (I ^ n).map j := by
    rw [Ideal.map_map, hc]
  refine AdicCompletion.induction_on I A (p := fun y => f y = y) x (fun u => ?_)
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  have h : mk I A u - j (u.val n) ∈ (I ^ n).map j := by
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
      pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  have h' := Ideal.mem_map_of_mem f h
  rw [hmap, map_sub, show f (j (u.val n)) = j (u.val n) from hf _] at h'
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  simpa only [sub_sub_sub_cancel_right] using ((I ^ n).map j).sub_mem h' h

#print axioms exists_completionLift
#print axioms completion_end_eq_id
end TorsionFields.Geometry.Disk
