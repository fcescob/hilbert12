import Universal.FiveGalois
import Universal.FiveCovered
import Universal.FiveTrace
import Universal.RadicalInertia
import Universal.ReadTuple

noncomputable section
namespace TorsionFields.Five
open NumberField IsDedekindDomain
open scoped Classical

def sO : 𝓞 K := ⟨sqrtThree,IsIntegral.of_pow (n := 2) (by decide)
  (by rw [sqrtThree_sq]; simpa using isIntegral_natCast (R := ℤ) (B := K) 3)⟩

lemma sO_sq : sO ^ 2 = 3 := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K (sO^2) = algebraMap (𝓞 K) K 3
  rw [map_pow,map_ofNat]
  exact sqrtThree_sq

def realize : Zsqrtd 3 →+* 𝓞 K :=
  Zsqrtd.lift ⟨sO,by rw [← sq,sO_sq]; norm_num⟩

lemma realize_val (z : Zsqrtd 3) : realize z = z.re + z.im * sO := rfl

lemma realize_injective : Function.Injective realize := by
  refine Zsqrtd.lift_injective _ fun n h => ?_
  have : -2 ≤ n ∧ n ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hl,hu⟩ := this
  interval_cases n <;> norm_num at h

instance : Fact p.Prime := ⟨p_prime⟩

def r : ZMod p := 29235612600
def omega3 : ZMod p := (-1-r*700002/37)/2
def n₃ := (p-1)/3

def coord : Zsqrtd 3 →+* ZMod p × ZMod p :=
  (Zsqrtd.lift ⟨r,by rw [← sq,r,r_sq]; norm_num⟩).prod
  (Zsqrtd.lift (R := ZMod p) (d := 3) ⟨-r, by decide⟩)

def residueChar (z : ZMod p × ZMod p) := (z.1/z.2)^n₃

def plus11 : Zsqrtd 3 := ⟨1,2⟩
def minus11 : Zsqrtd 3 := ⟨1,-2⟩
def spanP : Ideal (𝓞 K) := Ideal.span {(p:𝓞 K)}
def above11 (t : Zsqrtd 3) : Ideal (𝓞 K) := Ideal.span {realize t}

lemma p_pos : 0 < p := p_prime.pos
lemma p_gt_three : 3 < p := by decide
lemma spanP_ne_bot : spanP ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr p_pos.ne')

lemma full_trace : TraceConclusion L (F X₀ (principal 5)) :=
  single_trace_five norm_X₀_lt_one finrank_L (covered finrank_L)

end TorsionFields.Five
