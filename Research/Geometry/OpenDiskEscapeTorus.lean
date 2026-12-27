import Research.Geometry.TorusEscape
import Research.Geometry.TorusCyclotomic

/-! Torsion values on a formal torus and their pullback by semilinear ordinary coordinates. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing MvPowerSeries Filter

universe u
variable {J : Type*} [Finite J] {p : ℕ} [hp : Fact p.Prime]
  {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (maximalIdeal O) O]

/-- At every sufficiently high level the torsion grid detects a series nonzero modulo `p`. -/
theorem eventually_exists_torus (hmax : maximalIdeal O = Ideal.span {(p : O)})
    {g : MvPowerSeries J O} (hg : g.map (residue O) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S)
      (_ : IsDiscreteValuationRing S) (_ : IsAdicComplete (maximalIdeal S) S)
      (_ : Algebra O S) (_ : FaithfulSMul O S) (_ : IsLocalHom (algebraMap O S))
      (y : J → maximalIdeal S), (∀ j, (1 + (y j).val) ^ (p ^ n) = 1) ∧
        ¬ (p : S) ∣ evalSeries y g := by
  have : CharP (ResidueField O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (residue O),
      residue_eq_zero_iff, hmax]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨m, hm⟩ := TorusEscape.exists_subst_residue_ne_zero p hg
  let a := fun j => (1 + X () : MvPowerSeries Unit O) ^ (p ^ m j) - 1
  have ha (j : J) : constantCoeff (a j) = 0 := by simp [a]
  filter_upwards [eventually_exists_cyclotomic hmax hm] with n hn
  obtain ⟨S, _, _, _, _, _, _, _, t, ht, hnd⟩ := hn
  rw [evalSeries_subst _ a ha] at hnd
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, fun j => ?_, hnd⟩
  dsimp only [a]
  rw [map_sub, map_pow, map_add, map_one, evalSeries_X, add_sub_cancel,
    ← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow]

section Kernel
variable {A S : Type*} [CommRing A] [CommRing S] {H K : J → MvPowerSeries J A}

/-- Vanishing on a system of formal coordinates suffices; no convergence statement
for the inverse chart is needed. -/
private lemma ker_coordinates (hH : ∀ j, constantCoeff (H j) = 0)
    (hK : ∀ j, constantCoeff (K j) = 0) (hKH : ∀ j, (K j).subst H = X j)
    (ψ : MvPowerSeries J A →+* S) (hψ : ∀ j, ψ (H j) = 0)
    (hc : Function.Injective (ψ.comp C)) (g : MvPowerSeries J A) :
    ψ g = 0 ↔ constantCoeff g = 0 := by
  have hs := hasSubst_of_constantCoeff_zero hH
  have hk := hasSubst_of_constantCoeff_zero hK
  have hspan : Ideal.span (Set.range X) ≤
      RingHom.ker (ψ.comp (substAlgHom (R := A) hs).toRingHom) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ψ (substAlgHom hs (X j)) = 0
    rw [substAlgHom_X, hψ]
  let u := g - C (constantCoeff g)
  have hu : constantCoeff u = 0 := by simp [u]
  have hv := hspan (mem_span_X_of_constantCoeff_zero (constantCoeff_subst_eq_zero hk hK hu))
  change ψ (substAlgHom hs ((g - C (constantCoeff g)).subst K)) = 0 at hv
  rw [substAlgHom_apply, subst_comp_subst_apply hk hs, funext hKH, subst_self, id_eq,
    map_sub, sub_eq_zero] at hv
  rw [hv]
  exact map_eq_zero_iff _ hc

omit [Finite J] in
private lemma iterate_coordinates {G : MvPowerSeries J A →+* MvPowerSeries J A}
    {b : ℕ} (hG : ∀ j, G (H j) = (1 + H j) ^ b - 1) (n : ℕ) (j : J) :
    (G ^ n) (H j) = (1 + H j) ^ (b ^ n) - 1 := by
  induction n with
  | zero => rw [pow_zero b, pow_one, add_sub_cancel_left]; rfl
  | succ n ih =>
    rw [pow_succ G, RingHom.mul_def, RingHom.comp_apply, hG, map_sub, map_pow, map_add,
      map_one, ih, add_sub_cancel, pow_succ, pow_mul]
end Kernel

/-- The kernel of the chosen value is above the origin after iterating `G`. Its target
is integrally closed, so nondivisibility can later be propagated to all descendants. -/
theorem exists_torus_evaluation (hmax : maximalIdeal O = Ideal.span {(p : O)})
    (τ : O ≃+* O) (G : MvPowerSeries J O →+* MvPowerSeries J O)
    (hC : ∀ a, G (C a) = C (τ a)) {H K : J → MvPowerSeries J O}
    (hH : ∀ j, constantCoeff (H j) = 0) (hG : ∀ j, G (H j) = (1 + H j) ^ p - 1)
    (hK : ∀ j, constantCoeff (K j) = 0) (hHK : ∀ j, (H j).subst K = X j)
    (hKH : ∀ j, (K j).subst H = X j)
    {h : MvPowerSeries J O} (hh : h.map (residue O) ≠ 0) :
    ∃ (n : ℕ) (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsIntegrallyClosed S)
      (e : MvPowerSeries J O →+* S), (∀ g, e ((G ^ n) g) = 0 ↔ constantCoeff g = 0) ∧
        e p ≠ 0 ∧ ¬ e p ∣ e h := by
  have hs := hasSubst_of_constantCoeff_zero hH
  have hk := hasSubst_of_constantCoeff_zero hK
  have hne : (h.subst K).map (residue O) ≠ 0 := by
    intro hz
    have he : (h.subst K).subst H = h := by
      rw [subst_comp_subst_apply hk hs, funext hKH, subst_self]; rfl
    apply hh
    rw [← he, map_subst hs, hz, ← substAlgHom_apply (hs.map (residue O)), map_zero]
  obtain ⟨n, S, _, _, _, _, _, _, _, y, hy, hv⟩ := (eventually_exists_torus hmax hne).exists
  let e := (evalSeries (O := O) y).toRingHom.comp (substAlgHom (R := O) hk).toRingHom
  have he (g : MvPowerSeries J O) : e g = evalSeries y (g.subst K) := by
    rw [← substAlgHom_apply hk]; rfl
  have hc (a : O) : e (C a) = algebraMap O S a := by rw [he, subst_C, evalSeries_C]
  refine ⟨n, S, inferInstance, inferInstance, inferInstance, e, ?_, ?_, ?_⟩
  · apply ker_coordinates hH hK hKH (e.comp (G ^ n))
    · intro j
      rw [RingHom.comp_apply, iterate_coordinates hG, map_sub, map_pow, map_add, map_one,
        he, hHK, evalSeries_X, hy, sub_self]
    · have hsc : Function.Semiconj (C : O →+* MvPowerSeries J O) τ G := fun a => (hC a).symm
      have heq : ∀ a, ((e.comp (G ^ n)).comp C) a = algebraMap O S (τ^[n] a) := by
        intro a
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_pow, ← hsc.iterate_right n a, hc]
      exact fun a b hab => τ.injective.iterate n <| FaithfulSMul.algebraMap_injective O S <|
        (heq a).symm.trans (hab.trans (heq b))
  · rw [← map_natCast (C (σ := J) (R := O)), hc]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O S)).mpr
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  · rwa [map_natCast, he]

#print axioms eventually_exists_torus
#print axioms exists_torus_evaluation
end TorsionFields.Geometry.Disk
