import Universal.Compression
import Universal.RaySupport
import Universal.RayEigen
import SignedRay.CutField

/-! Section 8. The degree is bounded by the order of the single character,
not the size of the ray group used to describe it. -/
noncomputable section
namespace TorsionFields.Budget
open NumberField Module Hilbert12 Hilbert12.NyllBridge SignedRay.Effective
open DivisionFrobenius.Effective DivisionFrobenius.IdeleRay
open scoped Classical TorsionFields.Ray

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {m W r F : ℕ}

lemma deltaBound_pos (K : Type) [Field K] [NumberField K] (r : ℕ) : 0 < deltaBound K r :=
  Nat.mul_pos (pow_pos (SignedRay.delta_pos K) _) (by positivity)

lemma towerBound_pos (K : Type) [Field K] [NumberField K] (r : ℕ) (hF : 0 < F) :
    0 < towerBound K r F := by
  have := deltaBound_pos K r
  have := Nat.factorial_pos r
  unfold towerBound supportBound
  positivity

lemma ground_bound (K : Type) [Field K] [NumberField K] (hr : 2 ≤ r) :
    finrank ℚ K ≤ finrank ℚ K*r ∧ SignedRay.delta K ≤ deltaBound K r := by
  refine ⟨Nat.le_mul_of_pos_right _ (by omega),?_⟩
  exact (Nat.le_self_pow (by omega : r ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (finrank ℚ K * r * (r-1))))

lemma bound_compresses {f : Modulus E} (hw : W ≠ 0) (hm : 0 < m) (hmw : m ∣ W)
    (hf : FiniteSupport (places E W) f) :
    Ray.Compresses f (SignedRay.Hensel.boundModulus E hw) m := by
  refine ⟨fun _ => Finset.mem_univ _, fun v hv => ?_,fun v hv => ?_⟩
  · have hh := (mem_places hw v).mp (hf v (Ideal.dvd_iff_le.mpr hv))
    exact (Ideal.span_singleton_le_iff_mem _).mpr (v.asIdeal.pow_mem_of_mem hh 3 (by decide))
  · have hmem : (W:𝓞 E)^3 ∈ v.asIdeal := hv (Ideal.mem_span_singleton_self _)
    have hp := one_le_natExp v hw (v.isPrime.mem_of_pow_mem _ hmem)
    have hle := natExp_le_of_dvd v hm.ne' hw hmw
    have he : finiteExponents (SignedRay.Hensel.boundModulus E hw) v = natExp v (W^3) := by
      rw [finiteExponents_apply,natExp, Nat.cast_pow]
      rfl
    rw [he,natExp_pow v hw]
    omega

variable [Algebra E ℂ]

theorem bound_cut (f : Modulus E) (χ : RayClass f →* ℂˣ)
    (hm : 0 < m) (hχ : ∀ g, χ g ^ m = 1) (hmr : m ≤ r) (hw : 0 < W) (hmw : m ∣ W)
    (hf : FiniteSupport (places E W) f) (hW : W ≤ supportBound K r F)
    (hdeg : finrank ℚ E ≤ finrank ℚ K * r) (hδ : SignedRay.delta E ≤ deltaBound K r) :
    finrank E (quotientField f χ.ker) ≤ r ∧
      (discr (quotientField f χ.ker)).natAbs ≤ towerBound K r F := by
  let Y := quotientField f χ.ker
  have hr : finrank E Y ≤ r :=
    (SignedRay.Bridge.cut_rank f χ hm (MonoidHom.ext fun g => by
      rw [MonoidHom.pow_apply,hχ]; rfl)).trans hmr
  have hi : Y ≤ ray (SignedRay.Hensel.boundModulus E hw.ne') := by
    refine (bound_compresses hw.ne' hm hmw hf).contains hm (Ray.quotient_le f χ.ker) ?_
    intro g
    obtain ⟨a,rfl⟩ := Ray.label_onto (Ray.quotient_le f χ.ker) g
    rw [← map_pow,← MonoidHom.mem_ker,Ray.label_kernel,MonoidHom.mem_ker,map_pow,hχ]
  have he : Ideal.absNorm (SignedRay.Hensel.boundModulus E hw.ne').finite = W^(3*finrank ℚ E) := by
    change Ideal.absNorm (Ideal.span {((W:𝓞 E)^3)}) = _
    rw [← Nat.cast_pow,Ideal.absNorm_span_natCast,RingOfIntegers.rank,pow_mul]
  refine ⟨hr,(SignedRay.Bridge.absolute_bound _ (SignedRay.Bridge.cut_abelian f χ) hi).trans ?_⟩
  rw [towerBound,he,← pow_mul,Nat.mul_comm]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hδ _).trans (Nat.pow_le_pow_right (deltaBound_pos K r) hr)) ?_
  exact (Nat.pow_le_pow_left hW _).trans (Nat.pow_le_pow_right (hw.trans_le hW)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdeg) hr))

end TorsionFields.Budget
