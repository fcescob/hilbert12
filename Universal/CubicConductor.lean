import Universal.Compression
import Universal.ThreeRay
import Universal.CubicBadPrimes
import Universal.CubicRamified

noncomputable section
namespace TorsionFields.Five
open Hilbert12 NumberField IsDedekindDomain DivisionPoints.RayGroup
open DivisionFrobenius.Effective
open scoped Classical TorsionFields.Ray

private lemma finiteAbelian_L : IsFiniteAbelian K L :=
  ⟨inferInstance, inferInstance, fun _ _ => mul_comm' _ _⟩

private lemma aut_cube (σ : Gal(L/K)) : σ ^ 3 = 1 := by
  rw [← finrank_L, ← IsGalois.card_aut_eq_finrank]
  exact pow_card_eq_one'

private lemma conductor_support {f : Modulus K} (hf : (cft K).IsConductor L f)
    (v : HeightOneSpectrum (𝓞 K)) : f.finite ≤ v.asIdeal ↔ spanP ≤ v.asIdeal := by
  rw [spanP, Ideal.span_singleton_le_iff_mem, ← not_iff_not,
    DivisionPoints.Ray.not_finite_le_iff_forall_ramificationIdx_eq_one
      (cft K) L finiteAbelian_L hf v.asIdeal v.isPrime v.ne_bot]
  exact ⟨fun h hp => not_unramified_of_mem_p v hp h, unramified_L v⟩

-- Forgetting real places has kernel killed by two: a nonzero square is totally positive.
private lemma sign_kernel_sq (h : conductor.Divides (plusModulus K p))
    (g : RayClass (plusModulus K p)) (hg : rayClassMap h g = 1) : g ^ 2 = 1 := by
  obtain ⟨I, rfl⟩ := idealClass_surjective_exact _ g
  rw [rayClassMap_idealClass] at hg
  obtain ⟨a, ha, hI⟩ := exists_span_eq_of_idealClass_eq_one _ hg
  change I.val = Ideal.span {a} at hI
  rw [sq, ← map_mul]
  refine idealClass_eq_one_of_span _ (β := a * a) ?_ ?_
  · change RayCongruentOne (plusModulus K p) ((a : K) * a)
    refine ⟨(rayCongruentOne_mul ha ha).1, fun v _ => ?_⟩
    rw [map_mul, ← sq]
    exact sq_pos_of_ne_zero ((map_ne_zero v).mpr (rayCongruentOne_ne_zero ha))
  · change I.val * I.val = _
    rw [hI, Ideal.span_singleton_mul_span_singleton]

private lemma conductor_upper {f : Modulus K} (hf : (cft K).IsConductor L f) :
    L ≤ ray conductor := by
  have hc : Ray.Compresses f (plusModulus K p) 3 := by
    refine ⟨fun _ => Finset.mem_univ _, fun v => (conductor_support hf v).mp, fun v hv => ?_⟩
    have hp : (p : 𝓞 K) ∈ v.asIdeal := hv (Ideal.mem_span_singleton_self _)
    have h3 := Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (Nat.Coprime.cast (by decide : Nat.Coprime p 3)) hp
    rw [Ray.not_mem_depth (by decide : 3 ≠ 0) h3, mul_zero]
    exact Ray.depth (n := 1) (by rw [pow_one, Ideal.dvd_iff_le]; exact hv)
  have hs := hc.contains (by decide) (DivisionPoints.Ray.le_rayField_of_isConductor hf) aut_cube
  have h : conductor.Divides (plusModulus K p) := ⟨le_rfl, Finset.empty_subset _⟩
  refine le_rayField_of_ker (cft K) finiteAbelian_L h hs fun g hg => ?_
  change Ray.label hs g = 1
  have h2 : Ray.label hs g ^ 2 = 1 := by rw [← map_pow, sign_kernel_sq h g hg, map_one]
  have h3 := aut_cube (Ray.label hs g)
  rwa [pow_succ, h2, one_mul] at h3

/-- The signed conductor of the cyclic cubic is exactly p with no real places. -/
theorem conductor_exact : (cft K).IsConductor L conductor := by
  obtain ⟨f, hf, _⟩ := (cft K).existsUnique_signedConductor L finiteAbelian_L
  have h : conductor.Divides f := by
    refine ⟨?_, Finset.empty_subset _⟩
    change f.finite ≤ spanP
    rw [← spanP_radical, Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hprime⟩ => ?_
    have hne : P ≠ ⊥ := ne_bot_of_le_ne_bot spanP_ne_bot hP
    exact (conductor_support hf ⟨P, hprime, hne⟩).mpr hP
  rwa [Modulus.divides_antisymmetric h ((hf conductor).mp (conductor_upper hf))]

theorem le_conductor : L ≤ ray conductor :=
  DivisionPoints.Ray.le_rayField_of_isConductor conductor_exact

end TorsionFields.Five
