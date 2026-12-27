import Research.Geometry.Periodic
import DivisionPoints.RayGroup.Density

/-! Decomposition into signed ray classes at the residual moduli and the
principal-ideal description of the Deligne–Ribet relation. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField DivisionPoints.RayGroup
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K]

private abbrev Divisor (m : Modulus K) := {d : Id K // d.val ∣ m.finite}

private def residual (m : Modulus K) (d : Divisor m) : Modulus K :=
  ⟨d.property.choose, right_ne_zero_of_mul (d.property.choose_spec ▸ m.finite_ne_bot),
    m.realPlaces⟩

private lemma residual_spec (m : Modulus K) (d : Divisor m) :
    m.finite = d.val.val * (residual m d).finite := d.property.choose_spec

variable [NumberField K]

private lemma exists_cofactor (m : Modulus K) (a : Id K) :
    ∃ (d : Divisor m) (u : PrimeTo (residual m d)),
      d.val.val = a.val ⊔ m.finite ∧ a = d.val * awayId u := by
  let d : Divisor m := ⟨⟨a.val ⊔ m.finite, mem_nonZeroDivisors_iff_ne_zero.mpr
    (ne_bot_of_le_ne_bot m.finite_ne_bot le_sup_right)⟩, Ideal.dvd_iff_le.mpr le_sup_right⟩
  obtain ⟨u, hu⟩ := Ideal.dvd_iff_le.mpr (show a.val ≤ d.val.val from le_sup_left)
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ nonZeroDivisors.coe_ne_zero a)
  have hcop : u ⊔ (residual m d).finite = ⊤ := by
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero d.val)
    rw [Ideal.mul_sup, ← hu, ← residual_spec, Ideal.mul_top]
  exact ⟨d, ⟨u, hu0, hcop⟩, rfl, Subtype.ext hu⟩

/-- Divide the ideal and the finite modulus by their gcd, retaining all signs. -/
theorem exists_gcd_decomposition (m : Modulus K) (a : Id K) :
    ∃ (d : Id K) (r : Modulus K), d.val = a.val ⊔ m.finite ∧
      m.finite = d.val * r.finite ∧ m.realPlaces = r.realPlaces ∧
      ∃ u : PrimeTo r, a = d * awayId u := by
  obtain ⟨d, u, hd, hu⟩ := exists_cofactor m a
  exact ⟨d.val, residual m d, hd, residual_spec m d, rfl, u, hu⟩

namespace Model
variable (Y : Model K) [Algebra K ℂ]

/-- On each gcd stratum the orbit map factors through the corresponding
finite signed ray class group. -/
theorem periodic_finiteOrbit {P : Y.Pt ℂ} (hP : Y.Periodic P) : Y.FiniteOrbit P := by
  obtain ⟨m, hm⟩ := hP
  have hpos : 0 < m.finite.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨m.finite, mem_nonZeroDivisors_iff_ne_zero.mpr m.finite_ne_bot⟩
  let : Finite (Divisor m) := (Ideal.finite_setOfPred_absNorm_le₀ m.finite.absNorm).subset
    fun _ hd => Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hd)
  let f (d : Divisor m) (u : PrimeTo (residual m d)) := Y.act (d.val * awayId u) P
  have hfin (d : Divisor m) : (Set.range (f d)).Finite := by
    have hfact : Function.FactorsThrough (f d) (idealClass (residual m d)) := by
      intro u v huv
      exact hm _ _ ⟨d.val, residual m d, residual_spec m d, rfl, u, v, rfl, rfl, huv⟩
    let : Nonempty (Y.Pt ℂ) := ⟨P⟩
    obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hfact
    rw [hg]
    exact (Set.finite_range g).subset (Set.range_comp_subset_range ..)
  apply (Set.finite_iUnion hfin).subset
  rintro _ ⟨a, rfl⟩
  obtain ⟨d, u, -, hu⟩ := exists_cofactor m a
  exact Set.mem_iUnion.mpr ⟨d, u, congrArg (fun b => Y.act b P) hu.symm⟩

theorem periodicField_le_finiteField : Y.periodicField ≤ Y.finiteField := by
  rw [Y.periodicField_le]
  exact fun P hP hp => (Y.fieldOf_le_iff Y.FiniteOrbit Y.finiteField).mp le_rfl P hP
    (Y.periodic_finiteOrbit hp)

end Model

open FractionalIdeal

private lemma congruence_of_ray {r : Modulus K} {u v : PrimeTo r} {α : K}
    (hα : RayCongruentOne r α)
    (hu : (u.val : Fractional K) = spanSingleton (𝓞 K)⁰ α * (v.val : Fractional K)) :
    spanSingleton (𝓞 K)⁰ (α - 1) * (v.val : Fractional K) ≤ (r.finite : Fractional K) := by
  rw [spanSingleton_mul_le_iff]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_coeIdeal _).mp hz
  by_cases hy0 : y = 0
  · rw [hy0, map_zero, mul_zero]
    exact zero_mem _
  have hm : α * algebraMap (𝓞 K) K y ∈ (u.val : Fractional K) := by
    rw [hu]
    exact mem_singleton_mul.mpr ⟨_, mem_coeIdeal_of_mem _ hy, rfl⟩
  obtain ⟨x, -, hx⟩ := (mem_coeIdeal _).mp hm
  have hxy : RayCongruentOne r ((x : K) / (y : K)) := by
    rw [show (x : K) = α * (y : K) from hx,
      mul_div_cancel_right₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hy0)]
    exact hα
  exact (mem_coeIdeal _).mpr ⟨x - y, hxy.sub_mem_of_fraction hy0,
    by rw [map_sub, hx, sub_mul, one_mul]⟩

/-- Borger–de Smit, Proposition 4.3: the congruence is imposed on the
whole ideal `b`, even when `b` is not prime to the modulus. -/
theorem related_iff (m : Modulus K) (a b : Id K) :
    Related m a b ↔ ∃ α : Kˣ, (∀ w ∈ m.realPlaces, 0 < w (α : K)) ∧
      (a.val : Fractional K) = spanSingleton (𝓞 K)⁰ (α : K) * (b.val : Fractional K) ∧
      spanSingleton (𝓞 K)⁰ ((α : K) - 1) * (b.val : Fractional K) ≤ (m.finite : Fractional K) := by
  constructor
  · rintro ⟨d, r, hm, hs, u, v, rfl, rfl, huv⟩
    obtain ⟨α, hα, hu⟩ := (idealClass_eq_iff u v).mp huv
    refine ⟨Units.mk0 α (rayCongruentOne_ne_zero hα), ?_, ?_, ?_⟩
    · rw [hs]
      exact hα.2
    · simp only [Submonoid.coe_mul, awayId, Units.val_mk0, coeIdeal_mul, hu, mul_left_comm]
    · simp only [Submonoid.coe_mul, awayId, Units.val_mk0, hm, coeIdeal_mul]
      rw [mul_left_comm]
      have h := congruence_of_ray hα hu
      gcongr
  · rintro ⟨α, hpos, ha, hcong⟩
    obtain ⟨d, r, -, hm, hs, v, rfl⟩ := exists_gcd_decomposition m b
    have hd : (d.val : Fractional K) ≠ 0 := coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero d)
    have hv : (v.val : Fractional K) ≠ 0 := coeIdeal_ne_zero.mpr v.property.1
    simp only [Submonoid.coe_mul, awayId, hm, coeIdeal_mul] at hcong
    rw [spanSingleton_mul_le_iff, ← mem_div_iff_of_ne_zero (mul_ne_zero hd hv),
      mul_div_mul_left _ _ hd, div_eq_mul_inv] at hcong
    have ht : Generates r.finite v.val (1 : K) :=
      ⟨v.val, by rw [spanSingleton_one, one_mul], v.property.2⟩
    have h1 : IsSignedLift r v.val 1 (fun _ => true) 1 :=
      ⟨one_ne_zero, by rw [sub_self]; exact zero_mem _, fun _ _ => by simp⟩
    rw [hs] at hpos
    have hl : IsSignedLift r v.val 1 (fun _ => true) (α : K) :=
      ⟨α.ne_zero, hcong, fun w hw => ⟨fun _ => rfl, fun _ => hpos w hw⟩⟩
    have hray : RayCongruentOne r (α : K) := by
      simpa only [_root_.div_one] using rayCongruentOne_div_of_isSignedLift v.property.1 ht h1 hl
    obtain ⟨u, hu⟩ := exists_primeTo_of_isSignedLift v.property.1 ht hl
    refine ⟨d, r, hm, hs, u, v, ?_, rfl, (idealClass_eq_iff u v).mpr ⟨_, hray, hu⟩⟩
    apply Subtype.ext
    apply coeIdeal_injective (K := K)
    simp only [ha, Submonoid.coe_mul, awayId, coeIdeal_mul, hu, mul_left_comm]

#print axioms related_iff
#print axioms Model.periodicField_le_finiteField
#print axioms Model.periodic_finiteOrbit
end TorsionFields.Geometry
