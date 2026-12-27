import Research.Geometry.OrbitAction

/-! Simultaneous tail exponents for a single finite orbit. After taking the
gcd with the tail ideal, every prime avoiding the residual tail acts as a
permutation. This is separate from the conductor of the field of the point. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField Filter
open scoped Classical nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

namespace Model
variable (Y : Model K) {P : Y.Pt ℂ}

lemma finiteOrbit_act (h : Y.FiniteOrbit P) (d : Id K) : Y.FiniteOrbit (Y.act d P) := by
  apply Set.Finite.subset h
  rintro _ ⟨a,rfl⟩
  exact ⟨d*a,Y.act_mul d a P⟩

lemma defined_act (h : Y.Defined P) (d : Id K) : Y.Defined (Y.act d P) := by
  have := (Y.defined_iff P).mp h
  have hle := Y.pointField_act_le d P
  exact (Y.defined_iff _).mpr (FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle))

lemma finiteOrbit_tail (h : Y.FiniteOrbit P) (v : Place K) :
    ∃ n : ℕ, Y.Returns (Y.act (primeId v ^ n) P) v := by
  let f (n : ℕ) := Y.act (primeId v ^ n) P
  have hf : (Set.range f).Finite := h.subset (by
    rintro _ ⟨n,rfl⟩
    exact ⟨primeId v ^ n,rfl⟩)
  obtain ⟨i,j,hlt,he⟩ := hf.exists_lt_map_eq_of_forall_mem (fun n => Set.mem_range_self (f := f) n)
  refine ⟨i,j-i,Nat.sub_pos_of_lt hlt,?_⟩
  rw [← Y.act_mul,← pow_add,Nat.add_sub_of_le hlt.le]
  exact he.symm

/-- One ideal suffices, including primes dividing both the original ideal
and the conductor. The implication quantifies over *all* divisors `d` of
any multiple of this ideal. -/
theorem tail_ideal (hd : Y.Defined P) (h : Y.FiniteOrbit P) :
    ∃ B : Id K, ∀ (d : Id K) (r : Ideal (𝓞 K)), B.val ∣ d.val * r →
      ∀ v : Place K, ¬ r ≤ v.asIdeal → Y.Returns (Y.act d P) v := by
  let S := {v | ¬Y.Returns P v}
  have hs : S.Finite := (Y.finiteOrbit_action P hd h).2
  choose n hn using Y.finiteOrbit_tail h
  let B : Id K := ∏ v ∈ hs.toFinset, primeId v ^ n v
  refine ⟨B,fun d r hb v hv => ?_⟩
  by_cases hret : Y.Returns P v
  · exact Y.returns_act hret d
  have hdvd : v.asIdeal ^ n v ∣ B.val := by
    simp only [B,Submonoid.coe_finsetProd,SubmonoidClass.coe_pow,primeId]
    exact Finset.dvd_prod_of_mem (fun w : Place K => w.asIdeal ^ n w) (hs.mem_toFinset.mpr hret)
  obtain ⟨a,ha⟩ := v.prime.pow_dvd_of_dvd_mul_right (n v)
    (fun e => hv (Ideal.dvd_iff_le.mp e)) (hdvd.trans hb)
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ nonZeroDivisors.coe_ne_zero d)
  let c : Id K := ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩
  have he : d = primeId v ^ n v * c := Subtype.ext ha
  rw [he,Y.act_mul]
  exact Y.returns_act (hn v) c

end Model
end TorsionFields.Geometry
