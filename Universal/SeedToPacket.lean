import Universal.Budget
import Universal.Automorphisms
import Universal.Reciprocal

/-! Descent of the unnormalized Fourier transform of a padded Kummer table. -/

noncomputable section
namespace TorsionFields.Budget
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {r T : ℕ}

/-- The factor `m` clears the inverse Fourier denominator before descent. -/
private lemma integral_fourier {m : ℕ} (hm : 0 < m) (f : ℂ → ℂ)
    (hi : ∀ z, IsIntegral ℤ (f z)) (hf : ∀ (σ : Gal(ℂ/K)) z, σ (f z) = f (σ z)) :
    ∃ U : K[X], (∀ j, IsIntegral ℤ (U.coeff j)) ∧
      ∀ z : ℂ, z ^ m = 1 → U.eval₂ (algebraMap K ℂ) z = (m : ℂ) * f z := by
  let a (i : Fin m) := ∑ t ∈ nthRootsFinset m (1 : ℂ), f t * (t⁻¹) ^ i.val
  have ha (i : Fin m) : IsIntegral ℤ (a i) := by
    refine IsIntegral.sum _ fun t ht => (hi t).mul (IsIntegral.pow ?_ _)
    apply IsIntegral.of_pow hm
    rw [inv_pow, (mem_nthRootsFinset hm _).mp ht, inv_one]
    exact isIntegral_one
  have fixed (i : Fin m) (σ : Gal(ℂ/K)) : σ (a i) = a i := by
    unfold a
    rw [map_sum]
    refine sum_nbij' σ σ.symm (fun _ ht => map_mem_nthRootsFinset_one ht σ)
      (fun _ ht => map_mem_nthRootsFinset_one ht σ.symm)
      (fun _ _ => σ.symm_apply_apply _) (fun _ _ => σ.apply_symm_apply _) ?_
    intro t _
    rw [map_mul, hf, map_pow, map_inv₀]
  have descend (i : Fin m) : ∃ c : K, IsIntegral ℤ c ∧ algebraMap K ℂ c = a i := by
    have h : a i ∈ (⊥ : IntermediateField K ℂ) :=
      (mem_iff_fixed_complex _ (ha i).tower_top.isAlgebraic).mpr fun σ _ => fixed i σ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
    refine ⟨c, (isIntegral_algebraMap_iff (B := ℂ)).mp ?_, hc⟩
    rw [hc]
    exact ha i
  choose c hc he using descend
  refine ⟨∑ i, monomial i.val (c i), ?_, ?_⟩
  · intro j
    rw [finsetSum_coeff]
    refine IsIntegral.sum _ fun i _ => ?_
    rw [coeff_monomial]
    split
    · exact hc i
    · exact isIntegral_zero
  intro z hz
  refine Eq.trans ?_ (inverseFourier_eval hm (fun t => (m : ℂ) * f t) hz)
  simp only [eval₂_finsetSum, eval₂_monomial, he, inverseFourier,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0), a]

private def point {m : ℕ} (u : (ZMod m)ˣ) : ℂ := principal m ^ u.val.val

private lemma point_primitive {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    IsPrimitiveRoot (point u) m :=
  (principal_primitive m).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)

private lemma map_point {m : ℕ} [NeZero m] (σ : Gal(ℂ/K)) (u : (ZMod m)ˣ) :
    σ (point u) = point (cyc m σ.toRingEquiv * u) :=
  cyc_pow σ.toRingEquiv (principal_primitive m).pow_eq_one u.val

namespace Seed
variable (s : Seed K r T)

/-- Nonprimitive indices are padded by `1`, in particular all real indices. -/
private def table : ℂ → ℂ :=
  Function.extend point (fun u => s.root u ^ s.m) (fun _ => 1)

private lemma table_point (u : (ZMod s.m)ˣ) : s.table (point u) = s.root u ^ s.m := by
  have h : Function.Injective (point (m := s.m)) := fun _ _ he =>
    Units.ext (ZMod.val_injective _ ((principal_primitive s.m).pow_inj
      (ZMod.val_lt _) (ZMod.val_lt _) he))
  exact h.extend_apply _ _ u

private lemma table_other {z : ℂ} (hz : ¬∃ u : (ZMod s.m)ˣ, point u = z) : s.table z = 1 :=
  Function.extend_apply' _ _ _ hz

private lemma table_integral (z : ℂ) : IsIntegral ℤ (s.table z) := by
  by_cases h : ∃ u : (ZMod s.m)ˣ, point u = z
  · obtain ⟨u, rfl⟩ := h
    rw [s.table_point]
    exact (s.alg u).pow _
  · rw [s.table_other h]
    exact isIntegral_one

private lemma table_perm (σ : Gal(ℂ/K)) (z : ℂ) : σ (s.table z) = s.table (σ z) := by
  by_cases h : ∃ u : (ZMod s.m)ˣ, point u = z
  · obtain ⟨u, rfl⟩ := h
    rw [s.table_point, map_point, s.table_point, s.perm]
  · have h' : ¬∃ u : (ZMod s.m)ˣ, point u = σ z := by
      rintro ⟨u, hu⟩
      exact h ⟨_, by rw [← map_point σ.symm u, hu, σ.symm_apply_apply]⟩
    rw [s.table_other h, s.table_other h', map_one]

private lemma nonreal {m : ℕ} (hm : 2 < m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    starRingEnd ℂ z ≠ z := by
  intro h
  have hn : m ≠ 0 := by omega
  have hinv := (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn)).trans h
  have hsq : z ^ 2 = 1 := by
    rw [sq, ← inv_mul_cancel₀ (hz.ne_zero hn), hinv]
  exact hm.not_ge (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one _ hsq))

/-- At every embedding transport the table by a field automorphism. No
continuity is needed: the seed bound already controls each conjugate. -/
private lemma table_values [NumberField K] (hT : 0 < T) {U : K[X]}
    (hU : ∀ z : ℂ, z ^ s.m = 1 → U.eval₂ (algebraMap K ℂ) z = (s.m : ℂ) * s.table z)
    (φ : K →+* ℂ) (z : ℂ) (hz : z ^ s.m = 1) :
    U.eval₂ φ z ≠ 0 ∧ (starRingEnd ℂ z = z → U.eval₂ φ z = (s.m : ℂ)) ∧
    ‖U.eval₂ φ z‖ ≤ s.m * ((r : ℝ) * T) ^ s.m := by
  obtain ⟨t, ht⟩ := exists_complex_aut_of_embedding φ
  obtain ⟨y, rfl⟩ := t.surjective z
  have hy : y ^ s.m = 1 := t.injective (by rw [map_pow, hz, map_one])
  have he : U.eval₂ φ (t y) = t ((s.m : ℂ) * s.table y) := by
    change U.eval₂ φ (t.toRingHom y) = t.toRingHom _
    rw [← show t.toRingHom.comp (algebraMap K ℂ) = φ from RingHom.ext ht,
      ← hom_eval₂, hU y hy]
  have hm : (s.m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [he, map_mul, map_natCast]
  by_cases h : ∃ u : (ZMod s.m)ˣ, point u = y
  · obtain ⟨u, rfl⟩ := h
    rw [s.table_point, map_pow]
    refine ⟨mul_ne_zero hm (pow_ne_zero _ ((_root_.map_ne_zero t).mpr (s.nz u))), ?_, ?_⟩
    · exact fun hreal => (nonreal s.lo ((point_primitive u).map_of_injective t.injective) hreal).elim
    · rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (s.bound t u) _)
        (Nat.cast_nonneg _)
  · rw [s.table_other h, map_one, mul_one, Complex.norm_natCast]
    have hrt : (1 : ℝ) ≤ (r : ℝ) * T := by
      exact_mod_cast (show 1 ≤ r * T from Nat.mul_pos ((NeZero.pos s.m).trans_le s.hi) hT)
    exact ⟨hm, fun _ => rfl, le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hrt)⟩

end Seed

/-- A seed gives an integral packet with exactly the same root table on the
primitive indices, hence the same phase on every complex automorphism. -/
theorem packet_of_seed [NumberField K] (hT : 0 < T) (s : Seed K r T) (x : K) :
    ∃ p : Packet x r T, ∀ σ : RingAut ℂ, phaseOf p.root σ = phaseOf s.root σ := by
  obtain ⟨U, hi, hU⟩ := integral_fourier (NeZero.pos s.m) s.table s.table_integral s.table_perm
  have hv := s.table_values hT hU
  refine ⟨⟨s.m, s.lo.le, s.hi, U, hi, ?_, fun φ z hz => (hv φ z hz).2.2, s.root, ?_⟩,
    fun _ => rfl⟩
  · intro φ z hz
    refine ⟨(hv φ z hz).1, fun _ _ hreal => ?_⟩
    rw [(hv φ z hz).2.1 hreal, Complex.natCast_re]
    exact Nat.cast_pos.mpr (NeZero.pos _)
  · intro u
    change U.eval₂ _ (point u) = _
    rw [hU _ (point_primitive u).pow_eq_one, s.table_point]

end TorsionFields.Budget
