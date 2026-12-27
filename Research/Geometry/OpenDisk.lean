import Research.Geometry.HorizontalDensity
import Research.Geometry.DiskChartPoint
import Research.Ordinary

/-! A formal disk at a closed ordinary point, not necessarily rational
at the chosen prime. The coefficient extension can have arbitrary degree. -/
noncomputable section
namespace TorsionFields.Geometry
open IsLocalRing MvPowerSeries Rigidity.Chart PrimeSpectrum
open scoped Classical

/-- The arithmetic Frobenius fixes the centre only after twisting the
coefficients. The twist has finite order dividing the chosen return time. -/
structure OpenDisk (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (J : Type) [Fintype J] where
  hp : maximalIdeal O = Ideal.span {(p : O)}
  σ : O ≃+* O
  hσ : ∀ a, residue O (σ a) = residue O a ^ p
  a : ℕ
  pos : 0 < a
  period : σ.toRingHom ^ a = 1
  φ : MvPowerSeries J O →+* MvPowerSeries J O
  scalar : ∀ r, φ (C r) = C (σ r)
  frob : ∀ t, φ t - t ^ p ∈ Ideal.span {(p : MvPowerSeries J O)}
  center : ∀ t, constantCoeff (φ t) = σ (constantCoeff t)
  A : Matrix J J O
  ordinary : IsUnit A
  linear : jacobian (fun j => φ (X j)) = p • A

namespace OpenDisk
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] {J : Type} [Fintype J] (D : OpenDisk p O J)

abbrev R (O J : Type) [CommRing O] := MvPowerSeries J O

def origin (O J : Type) [CommRing O] [IsDomain O] : PrimeSpectrum (R O J) :=
  ⟨RingHom.ker constantCoeff,RingHom.ker_isPrime _⟩

abbrev f := D.φ ^ D.a
abbrev q := p ^ D.a
abbrev F (j : J) := D.φ (X j)

lemma F_zero (j : J) : constantCoeff (D.F j) = 0 := by
  rw [F,D.center,constantCoeff_X,map_zero]

lemma F_reduce (j : J) : (D.F j).map (residue O) = X j ^ p := by
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (D.frob (X j))
  have hz : residue O (p : O) = 0 := (residue_eq_zero_iff _).mpr (D.hp.symm ▸
    Ideal.mem_span_singleton_self _)
  have h := congrArg (MvPowerSeries.map (residue O)) ht
  rw [map_sub,map_pow,MvPowerSeries.map_X,map_mul,← map_natCast (C (σ := J) (R := O)),
    MvPowerSeries.map_C,hz,map_zero] at h
  exact sub_eq_zero.mp (h.trans (zero_mul _))

lemma scalar_pow (n : ℕ) (r : O) : (D.φ ^ n) (C r) = C ((D.σ.toRingHom ^ n) r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',RingHom.mul_def,RingHom.mul_def,RingHom.comp_apply,
      RingHom.comp_apply,ih,D.scalar]
    rfl

lemma f_scalar (r : O) : D.f (C r) = C r := by rw [f,D.scalar_pow,D.period]; rfl

lemma center_pow (n : ℕ) (t : R O J) :
    constantCoeff ((D.φ ^ n) t) = (D.σ.toRingHom ^ n) (constantCoeff t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',RingHom.mul_def,RingHom.mul_def,RingHom.comp_apply,
      RingHom.comp_apply,D.center,ih]
    rfl

lemma f_center (t : R O J) : constantCoeff (D.f t) = constantCoeff t := by
  rw [f,D.center_pow,D.period]; rfl

lemma f_frob (t : R O J) : D.f t - t ^ D.q ∈ Ideal.span {(p : R O J)} :=
  Rigidity.InverseSpectrum.verticalIterate D.frob D.a t

lemma f_origin : comap D.f (origin O J) = origin O J := by
  apply PrimeSpectrum.ext
  ext t
  change constantCoeff (D.f t) = 0 ↔ constantCoeff t = 0
  rw [D.f_center]

lemma q_gt_one : 1 < D.q := one_lt_pow₀ (Fact.out : p.Prime).one_lt D.pos.ne'

#print axioms f_center
#print axioms f_frob
end OpenDisk
end TorsionFields.Geometry
