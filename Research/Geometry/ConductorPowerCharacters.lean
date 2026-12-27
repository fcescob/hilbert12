import Research.Geometry.ConductorPower

/-! Removal of varying exceptional conductors for characters on signed principal rays. -/
noncomputable section
namespace TorsionFields.Geometry.ConductorPower
open Hilbert12 Hilbert12.NyllBridge Hilbert12.SignedIntersection NumberField PadicInt
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {b : Modulus K}

/-- The test holds on a signed subray with no additional exceptional places. -/
def RaySmall (b : Modulus K) (P : rayUnits b → Prop) : Prop :=
  ∃ m : Modulus K, (finiteExponents m).support ⊆ (finiteExponents b).support ∧
    m.realPlaces ⊆ b.realPlaces ∧ ∀ a : rayUnits b, RayCongruentOne m a.val.val → P a

/-- The test on the fixed ray needs further precision only above `p`. -/
def PrimeSmall (p : ℕ) {b : Modulus K} (P : rayUnits b → Prop) : Prop :=
  ∃ N : ℕ, ∀ a : rayUnits b, AtPrime p N a.val.val → P a

theorem primeSmall_of_raySmall (hp : p.Prime) {P Q : rayUnits b → Prop}
    (h : RaySmall b P) (hpow : ∀ a : rayUnits b, ∀ r : ℕ, r.Coprime p → P (a ^ r) → Q a) :
    PrimeSmall p Q := by
  obtain ⟨m, hs, hsign, hm⟩ := h
  obtain ⟨N, r, -, hc, hr⟩ := exists_ray_power hp hs hsign
  refine ⟨N, fun a ha => hpow a r hc (hm (a ^ r) ?_)⟩
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  exact hr _ a.property ha

section Groups

variable {G : Type*} [Group G]

/-- Each `p`-group quotient separately discards all the varying off-`p` conditions. -/
theorem pGroup_primeSmall (hp : p.Prime) (χ : rayUnits b →* G) (V : Subgroup G) [V.Normal]
    (hV : IsPGroup p (G ⧸ V)) (h : RaySmall b (fun a => χ a ∈ V)) :
    PrimeSmall p (fun a : rayUnits b => χ a ∈ V) := by
  apply primeSmall_of_raySmall hp h
  intro a r hc ha
  rw [map_pow] at ha
  let q := QuotientGroup.mk' V
  obtain ⟨n, hn⟩ := hV (q (χ a))
  apply (QuotientGroup.eq_one_iff _).mp
  apply (pow_eq_one_iff_of_coprime (hc.pow_right n)).mp
  refine ⟨?_, hn⟩
  change q (χ a) ^ r = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ha

/-- Neighborhood formulation for any pro-`p` target, using its basis of open normal
subgroups with `p`-group quotient. No commutativity of the target is required. -/
theorem proP_primeSmall [TopologicalSpace G] (hp : p.Prime) (χ : rayUnits b →* G)
    (hpro : ∀ U ∈ 𝓝 (1 : G), ∃ (V : Subgroup G) (_ : V.Normal),
      (V : Set G) ∈ 𝓝 (1 : G) ∧ (V : Set G) ⊆ U ∧ IsPGroup p (G ⧸ V))
    (hχ : ∀ U ∈ 𝓝 (1 : G), RaySmall b (fun a => χ a ∈ U)) :
    ∀ U ∈ 𝓝 (1 : G), PrimeSmall p (fun a : rayUnits b => χ a ∈ U) := by
  intro U hU
  obtain ⟨V, hnormal, hV, hle, hpg⟩ := hpro U hU
  obtain ⟨N, hN⟩ := pGroup_primeSmall hp χ V hpg (hχ V hV)
  exact ⟨N, fun a ha => hle (hN a ha)⟩

end Groups

section Reductions

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- If the image is principal under `f`, its image under the deeper reduction `g`
has `p`-power order. This works for arbitrary rings, including matrix rings. -/
theorem reduction_primeSmall (hp : p.Prime) (χ : rayUnits b →* R)
    (f : R →+* S) (g : R →+* T) (hf : (p : R) ∈ RingHom.ker f) {n : ℕ}
    (hker : RingHom.ker f ^ n ≤ RingHom.ker g)
    (h : RaySmall b (fun a => g (χ a) = 1)) :
    PrimeSmall p (fun a : rayUnits b => f (χ a) = 1 → g (χ a) = 1) := by
  apply primeSmall_of_raySmall hp h
  intro a r hc hr ha
  rw [map_pow, map_pow] at hr
  have h₁ : χ a - 1 ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, ha, map_one, sub_self]
  have h₂ := hker (Ideal.pow_le_pow_right (Nat.le_succ n)
    (pow_sub_pow_mem (Commute.one_right _) h₁ hf n))
  rw [one_pow, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero] at h₂
  exact (pow_eq_one_iff_of_coprime (hc.pow_right n)).mp ⟨hr, h₂⟩

private theorem matrix_ker_pow_le {n : ℕ} {f : R →+* S} {g : R →+* T}
    (h : RingHom.ker f ^ n ≤ RingHom.ker g) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    RingHom.ker (f.mapMatrix (m := ι)) ^ n ≤ RingHom.ker (g.mapMatrix (m := ι)) := by
  have hpow (d : ℕ) : RingHom.ker (f.mapMatrix (m := ι)) ^ d ≤
      Ideal.matrix ι (RingHom.ker f ^ d) := by
    induction d with
    | zero =>
      intro A _
      rw [Ideal.mem_matrix, Submodule.pow_zero, Ideal.one_eq_top]
      exact fun _ _ => Submodule.mem_top
    | succ d ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro A hA B hB
      rw [RingHom.mem_ker, RingHom.mapMatrix_apply, ← Matrix.ext_iff] at hB
      rw [Ideal.mem_matrix]
      intro i j
      rw [Matrix.mul_apply]
      apply Ideal.sum_mem
      intro k _
      refine Ideal.mul_mem_mul ((Ideal.mem_matrix _ _ _).mp (ih hA) i k) ?_
      exact RingHom.mem_ker.mpr (hB k j)
  intro A hA
  rw [RingHom.mem_ker, RingHom.mapMatrix_apply, ← Matrix.ext_iff]
  exact fun i j => RingHom.mem_ker.mp (h ((Ideal.mem_matrix _ _ _).mp (hpow n hA) i j))

end Reductions

section Padic

variable [Fact p.Prime]

private theorem padic_ker_pow_le (n : ℕ) :
    RingHom.ker (toZModPow (p := p) 1) ^ n ≤ RingHom.ker (toZModPow n) := by
  rw [ker_toZModPow, ker_toZModPow, pow_one, Ideal.span_singleton_pow]

omit [Fact p.Prime] in
private theorem fixed_level {P : ℕ → rayUnits b → Prop}
    (h₁ : RaySmall b (P 1)) (h : ∀ n, PrimeSmall p (fun a : rayUnits b => P 1 a → P n a)) :
    ∃ m : Modulus K, (finiteExponents m).support ⊆ (finiteExponents b).support ∧
      m.realPlaces ⊆ b.realPlaces ∧ ∀ n, PrimeSmall p (fun a : rayUnits b =>
        RayCongruentOne m a.val.val → P n a) := by
  obtain ⟨m, hs, hsign, hm⟩ := h₁
  refine ⟨m, hs, hsign, fun n => ?_⟩
  obtain ⟨N, hN⟩ := h n
  exact ⟨N, fun a ha hr => hN a ha (hm a hr)⟩

/-- On principal units, no extra exceptional congruence is needed even at a single level. -/
theorem unit_primeSmall (χ : rayUnits b →* ℤ_[p]ˣ) (n : ℕ)
    (hχ : RaySmall b (fun a => toZModPow n (χ a).val = 1)) :
    PrimeSmall p (fun a : rayUnits b => toZModPow 1 (χ a).val = 1 →
      toZModPow n (χ a).val = 1) := by
  refine reduction_primeSmall (Fact.out : p.Prime) ((Units.coeHom _).comp χ)
    (toZModPow 1) (toZModPow n) ?_ (padic_ker_pow_le n) hχ
  rw [ker_toZModPow, pow_one, Ideal.mem_span_singleton]

/-- For a unit character, the one fixed ray needed for reduction modulo `p` suffices
at every precision; only the local conditions above `p` have to be deepened. -/
theorem unit_conductor (χ : rayUnits b →* ℤ_[p]ˣ)
    (hχ : ∀ n : ℕ, RaySmall b (fun a => toZModPow n (χ a).val = 1)) :
    ∃ m : Modulus K, (finiteExponents m).support ⊆ (finiteExponents b).support ∧
      m.realPlaces ⊆ b.realPlaces ∧ ∀ n : ℕ, PrimeSmall p (fun a : rayUnits b =>
        RayCongruentOne m a.val.val → toZModPow n (χ a).val = 1) := by
  apply fixed_level (P := fun n a => toZModPow n (χ a).val = 1) (hχ 1)
  exact fun n => unit_primeSmall χ n (hχ n)

/-- A matrix congruent to the identity modulo `p` needs only local precision above `p`. -/
theorem matrix_primeSmall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : rayUnits b →* Matrix ι ι ℤ_[p]) (n : ℕ)
    (hχ : RaySmall b (fun a => (χ a).map (toZModPow n) = 1)) :
    PrimeSmall p (fun a : rayUnits b => (χ a).map (toZModPow 1) = 1 →
      (χ a).map (toZModPow n) = 1) := by
  refine reduction_primeSmall (Fact.out : p.Prime) χ (toZModPow 1).mapMatrix
    (toZModPow n).mapMatrix ?_ (matrix_ker_pow_le (padic_ker_pow_le n) ι) hχ
  rw [RingHom.mem_ker, map_natCast, ← Matrix.ext_iff]
  intro i j
  rw [Matrix.natCast_apply, Matrix.zero_apply, ZMod.natCast_eq_zero_iff, pow_one]
  split <;> simp

/-- Matrix version, with entrywise reduction, without a diagonalizability hypothesis. -/
theorem matrix_conductor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : rayUnits b →* Matrix ι ι ℤ_[p])
    (hχ : ∀ n : ℕ, RaySmall b (fun a => (χ a).map (toZModPow n) = 1)) :
    ∃ m : Modulus K, (finiteExponents m).support ⊆ (finiteExponents b).support ∧
      m.realPlaces ⊆ b.realPlaces ∧ ∀ n : ℕ, PrimeSmall p (fun a : rayUnits b =>
        RayCongruentOne m a.val.val → (χ a).map (toZModPow n) = 1) := by
  apply fixed_level (P := fun n a => (χ a).map (toZModPow n) = 1) (hχ 1)
  exact fun n => matrix_primeSmall χ n (hχ n)

end Padic

#print axioms proP_primeSmall
#print axioms unit_conductor
#print axioms matrix_conductor
end TorsionFields.Geometry.ConductorPower
