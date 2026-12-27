import Research.Geometry.ConductorTuple
import Research.Geometry.RankRayUnit

/-! Characters continuous for changing rays with fixed support become
continuous on the tuple of principal p-units after one fixed power. No
surjectivity or openness of the diagonal map is used. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter ConductorPower PadicInt Multiplicative
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime]

lemma norm_one_of_close {a : ℚ_[p]} (h : ‖a-1‖ < 1) : ‖a‖ = 1 := by
  have he : ‖a + -1‖ < ‖(-1 : ℚ_[p])‖ := by rw [← sub_eq_add_neg,norm_neg,norm_one]; exact h
  simpa only [norm_neg,norm_one] using Padic.norm_eq_of_norm_add_lt_right he

lemma pow_sub_one_coprime (a : ℚ_[p]) (ha : ‖a-1‖ < 1) {r : ℕ} (hr : r.Coprime p) :
    ‖a^r - 1‖ = ‖a-1‖ := by
  let x : ℤ_[p] := ⟨a,(norm_one_of_close ha).le⟩
  have he : toZMod x = 1 := by
    have h : x-1 ∈ RingHom.ker toZMod := by
      rw [ker_toZMod,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_isUnit_iff]
      exact ha
    exact ((RingHom.sub_mem_ker_iff toZMod).mp h).trans (map_one _)
  let S := ∑ i ∈ Finset.range r, x ^ i
  have hs : IsUnit S := by
    rw [← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,RingHom.mem_ker]
    simpa [S,he,ZMod.natCast_eq_zero_iff] using (Fact.out : p.Prime).coprime_iff_not_dvd.mp hr.symm
  have hnorm : ‖(∑ i ∈ Finset.range r, a ^ i)‖ = 1 := by
    have he := PadicInt.isUnit_iff.mp hs
    rw [PadicInt.norm_def] at he
    simpa only [S,coe_sum,coe_pow] using he
  rw [← geom_sum_mul,norm_mul,hnorm,one_mul]

lemma pow_sub_one_le (a : ℚ_[p]) (ha : ‖a‖ = 1) (r : ℕ) : ‖a^r - 1‖ ≤ ‖a-1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show a^(r+1)-1 = (a^r-1)*a+(a-1) by ring]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ le_rfl)
    rwa [norm_mul,ha,mul_one]

/-- The order of the residue group is the only power that can be needed to
remove all off-p conductors. -/
theorem residue_power_control (a : ℚ_[p]) {r : ℕ} (hr : r.Coprime p)
    (h : ‖a^r - 1‖ < 1) : ‖a^(p-1) - 1‖ ≤ ‖a^r - 1‖ := by
  have ha := norm_one_of_close h
  have hne : r ≠ 0 := by
    rintro rfl
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hr.symm (dvd_zero _)
  have hh : ‖a‖ = 1 := by
    rw [norm_pow] at ha
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hne).mp (ha.trans (one_pow r).symm)
  let x : ℤ_[p] := ⟨a,hh.le⟩
  have hx : IsUnit x := PadicInt.isUnit_iff.mpr hh
  have he : ‖a^(p-1) - 1‖ < 1 := by
    have hres : toZMod (x^(p-1)) = toZMod 1 := by
      rw [map_one,map_pow]
      exact ZMod.pow_card_sub_one_eq_one (hx.map toZMod).ne_zero
    have he := (RingHom.sub_mem_ker_iff toZMod).mpr hres
    rwa [ker_toZMod,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_isUnit_iff,
      PadicInt.norm_def,coe_sub,coe_pow,coe_one] at he
  rw [← pow_sub_one_coprime _ he hr,← pow_mul,mul_comm, pow_mul]
  exact pow_sub_one_le _ ha _

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {m : Modulus K} (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hj : Function.Injective j)

include hj in
theorem tendsto_of_raySmall (f : principalRayUnits m →* ℚ_[p]ˣ)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖(f x).val-1‖ < ε)) :
    Tendsto (fun x => (f x).val ^ (p-1)) (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  suffices PrimeSmall p (fun x : principalRayUnits m => ‖(f x).val^(p-1)-1‖ < ε) by
    simpa only [dist_eq_norm_sub] using this.eventually_rayTuple ι j hm hj
  apply primeSmall_of_raySmall (Fact.out : p.Prime) (h (min 1 ε) (lt_min one_pos hε))
  intro x r hr hx
  rw [map_pow,Units.val_pow_eq_pow_val,lt_min_iff] at hx
  exact lt_of_le_of_lt (residue_power_control _ hr hx.1) hx.2

include hj in
theorem tendsto_add_of_raySmall (f : principalRayUnits m →* Multiplicative ℚ_[p])
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖(f x).toAdd‖ < ε)) :
    Tendsto f (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 1) := by
  suffices Tendsto (fun x => (f x).toAdd) (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 0) from
    (continuous_ofAdd.tendsto (0 : ℚ_[p])).comp this
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  suffices PrimeSmall p (fun x : principalRayUnits m => ‖(f x).toAdd‖ < ε) by
    simpa only [dist_zero_right] using this.eventually_rayTuple ι j hm hj
  apply primeSmall_of_raySmall (Fact.out : p.Prime) (h ε hε)
  intro x r hr hx
  rwa [map_pow,toAdd_pow,nsmul_eq_mul,norm_mul,Padic.norm_natCast_eq_one_iff.mpr hr.symm,one_mul] at hx

#print axioms residue_power_control
#print axioms tendsto_of_raySmall
#print axioms tendsto_add_of_raySmall
end TorsionFields.Geometry.RankTest
