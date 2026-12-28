import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {m : Modulus K}

/-- Translate by enlarging the period ideal without moving the marked scalar. -/
theorem exists_frame_translate (hK : ImaginaryQuadratic K) (p : FramedMark m) (a : PrimeTo m) :
    ∃ q : FramedMark m, q.val.1 0 = p.val.1 0 ∧ q.val.2 0 = p.val.2 0 / (a.val : Fractional K) ∧
      (cmFramedPointModel hK.1 m).action a (Quotient.mk _ p) = Quotient.mk _ q := by
  have ha : (a.val : Fractional K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr a.property.1
  obtain ⟨hI, hx⟩ := (cmFramedAdmissible_data m p).1
  have hle : p.val.2 0 ≤ p.val.2 0 / (a.val : Fractional K) := by
    calc
      _ = (a.val : Fractional K) * (p.val.2 0 / (a.val : Fractional K)) :=
        (mul_div_cancel₀ _ ha).symm
      _ ≤ 1 * (p.val.2 0 / (a.val : Fractional K)) := mul_left_mono FractionalIdeal.coeIdeal_le_one
      _ = _ := one_mul _
  obtain ⟨q, hqx, hqI⟩ := exists_cmFramedRepresentative hK.1 m (p.val.1 0) _
    (div_ne_zero hI ha) (fun b hb => hle (hx b hb))
  refine ⟨q, hqx, hqI, ((cmFramedPointModel hK.1 m).action_spec a p q).mpr ?_⟩
  refine (cmFramedActs_iff m a p q).mpr ⟨1, one_ne_zero, ?_, ?_⟩
  · rw [FractionalIdeal.spanSingleton_one, one_mul, hqI, mul_div_cancel₀ _ ha]
  · rw [hqx, one_mul, sub_self]
    exact (q.val.2 0).zero_mem

/-- A ray multiplier carrying one period ideal onto the other identifies equal marks.
Lift the inverse of its denominator modulo the modulus; both resulting errors kill the mark. -/
private theorem frame_relation_of_ray (p q : FramedMark m) (hx : p.val.1 0 = q.val.1 0)
    {u : K} (hu : RayCongruentOne m u)
    (hI : FractionalIdeal.spanSingleton (𝓞 K)⁰ u * p.val.2 0 = q.val.2 0) :
    (cmFramedPointProgram K).Relation m p q := by
  refine (cmFramedRelation_iff m p q).mpr ⟨u, SignedIntersection.rayCongruentOne_ne_zero hu, hI, ?_⟩
  obtain ⟨s, t, _, ht, hdiv, htU, hst⟩ := hu.1
  obtain ⟨v, hv⟩ := htU.exists_right_inv
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
  have ht' : 1 - t * r ∈ m.finite := by
    apply Ideal.Quotient.eq.mp
    rw [map_one, map_mul, hv]
  have hs' : 1 - s * r ∈ m.finite := by
    apply Ideal.Quotient.eq.mp
    rw [map_one, map_mul, Ideal.Quotient.eq.mpr hst, hv]
  have hmul : u * algebraMap (𝓞 K) K t = algebraMap (𝓞 K) K s :=
    (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ht)).mp hdiv
  have he : q.val.1 0 - u * p.val.1 0 =
      algebraMap (𝓞 K) K (1 - s * r) * q.val.1 0 -
        u * (algebraMap (𝓞 K) K (1 - t * r) * p.val.1 0) := by
    rw [hx, map_sub, map_sub, map_one, map_mul, map_mul, ← hmul]
    ring
  rw [he]
  refine Submodule.sub_mem (q.val.2 0 : Submodule (𝓞 K) K)
    ((cmFramedAdmissible_data m q).1.2 _ (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hs')) ?_
  rw [← hI]
  exact FractionalIdeal.mem_singleton_mul.mpr ⟨_,
    (cmFramedAdmissible_data m p).1.2 _ (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ht'), rfl⟩

/-- The arithmetic action on framed CM marks depends only on the ray class. -/
theorem frame_action_eq_of_idealClass_eq (hK : ImaginaryQuadratic K) {a b : PrimeTo m}
    (hab : idealClass m a = idealClass m b) :
    (cmFramedPointModel hK.1 m).action a = (cmFramedPointModel hK.1 m).action b := by
  obtain ⟨u, hu, hmul⟩ := (ArithmeticFormula.rayClass_eq_iff_principal_multiplier m
    (integralToFractional m b) (integralToFractional m a)).mp hab.symm
  change (b.val : Fractional K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ u = (a.val : Fractional K)
    at hmul
  funext P
  refine Quotient.inductionOn P ?_
  intro p
  obtain ⟨q, hqx, hqI, hq⟩ := exists_frame_translate hK p a
  obtain ⟨r, hrx, hrI, hr⟩ := exists_frame_translate hK p b
  rw [hq, hr]
  apply Quotient.sound
  refine frame_relation_of_ray q r (hqx.trans hrx.symm) hu ?_
  have ha : (a.val : Fractional K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr a.property.1
  have hb : (b.val : Fractional K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr b.property.1
  apply mul_left_cancel₀ hb
  rw [← mul_assoc, hmul, hqI, hrI, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]

/-- Descent of inverse-ideal transport to a multiplicative action of the ray class group. -/
theorem exists_frame_ray_action (hK : ImaginaryQuadratic K) (m : Modulus K) :
    ∃ ρ : RayClass m →* Function.End (cmFramedPointModel hK.1 m).Points,
      ∀ a : PrimeTo m, ρ (idealClass m a) = (cmFramedPointModel hK.1 m).action a := by
  choose rep hrep using idealClass_surjective_exact m
  let M := cmFramedPointModel hK.1 m
  have h (a : PrimeTo m) : M.action (rep (idealClass m a)) = M.action a :=
    frame_action_eq_of_idealClass_eq hK (hrep _)
  refine ⟨{ toFun := fun c => M.action (rep c), map_one' := ?_, map_mul' := ?_ }, h⟩
  · rw [← map_one (idealClass m), h, map_one]
  · intro c d
    rw [← map_mul]
    exact frame_action_eq_of_idealClass_eq hK (by rw [hrep, map_mul, hrep, hrep])

end TorsionFields.Combined
