import Research.Geometry.ControlInduction
import Research.Geometry.AnchorMoving

/-! The local implication used to descend from the periodic part of a
rational block, and simultaneous open conditions on its partial products. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  [IsProper Y.π] {x : Y.genericFiber}

/-- The good open is a condition on the image alone. Both points must be
on the arithmetic subvariety, and the same prime power occurs twice. -/
def TransientLocalTest (x : Y.genericFiber) (r : Place K) (V : Y.genericFiber.Opens) : Prop :=
  ∀ (u : IdeleGroup K) (M : MovingIdeals u),
    Fixes (recK K u) Y.stableSubsystem.model.finiteField →
    ∀ c a : Y.Pt ℂ, Y.supportPoint c ∈ V → Y.supportPoint c ∈ closure {x} →
      Y.supportPoint a ∈ closure {x} → ∀ N : ℕ, 0 < N →
      Y.act (primeId r ^ N) c = c → Y.act (primeId r ^ N) a = c →
      (∀ᶠ n in atTop, Y.act (M.a n) c = c) → ∀ᶠ n in atTop, Y.act (M.a n) a = a

omit [Algebra K ℂ] [IsProper Y.π] in
/-- Remove the finitely many bad places and the residue characteristics of
one fixed auxiliary operator, simultaneously over each rational place. -/
theorem eventually_transient_placesAbove (v : Place K)
    (hx : ∀ᶠ r : Place K in cofinite, Y.genericEnd (primeId r) x = x) :
    ∀ᶠ ℓ : Place ℚ in cofinite, ∀ r ∈ placesAbove K ℓ,
      Y.genericEnd (primeId r) x = x ∧ (norm v).Coprime (norm r) := by
  have hn : Ideal.span {(norm v : 𝓞 K)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h : ∀ᶠ r : Place K in cofinite,
      Y.genericEnd (primeId r) x = x ∧ (norm v).Coprime (norm r) := by
    filter_upwards [hx,(Ideal.finite_factors hn).eventually_cofinite_notMem] with r hr hbad
    obtain ⟨p,n,_,hp,hprime,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow r.asIdeal
    rw [show norm r = p ^ n from he]
    refine ⟨hr, (hprime.coprime_iff_not_dvd.mpr ?_).symm.pow_right n⟩
    intro hd
    exact hbad (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      (r.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) hp)))
  have hb := (eventually_cofinite.mp h).image (finitePlaceBelow (K := ℚ))
  filter_upwards [hb.eventually_cofinite_notMem] with ℓ hℓ r hr
  exact by_contra fun hbad => hℓ ⟨r,hbad,mem_placesAbove.mp hr⟩

/-- All partial products are tested on a single open containing `x`. The
open may depend on the block and the tail lengths, but must be chosen
before taking a point of the auxiliary inverse tree. -/
theorem exists_transient_product_open {R : Finset (Place K)}
    (hf : ∀ r ∈ R, Y.genericEnd (primeId r) x = x)
    (hl : ∀ r ∈ R, ∃ V : Y.genericFiber.Opens, x ∈ V ∧ Y.TransientLocalTest x r V)
    (n : Place K → ℕ) :
    ∃ W : Y.genericFiber.Opens, x ∈ W ∧ ∀ P : Y.Pt ℂ, Y.supportPoint P ∈ W →
      Y.supportPoint P ∈ closure {x} → ∀ T : Finset (Place K), T ⊆ R →
        let Q := Y.act (∏ r ∈ T, primeId r ^ n r) P
        Y.supportPoint Q ∈ closure {x} ∧ ∀ r ∈ T,
          ∃ V : Y.genericFiber.Opens, Y.supportPoint Q ∈ V ∧ Y.TransientLocalTest x r V := by
  choose! V hxV hV using hl
  let B : Set Y.genericFiber := ⋂ r ∈ R, (V r : Set Y.genericFiber)
  have hB : IsOpen B := isOpen_biInter_finset fun r _ => (V r).isOpen
  let t (T : Finset (Place K)) := ∏ r ∈ T, primeId r ^ n r
  have ht (T : Finset (Place K)) (hT : T ⊆ R) : Y.genericEnd (t T) x = x := by
    refine Finset.prod_induction (fun r => primeId r ^ n r) (fun a => Y.genericEnd a x = x)
      ?_ ?_ (fun r hr => Y.geometricEnd_pow_fixed (hf r (hT hr)) _)
    · intro a b ha hb
      rw [Y.genericEnd_mul,Scheme.Hom.comp_apply,ha,hb]
    · rw [Y.genericEnd_one]; rfl
  let W : Y.genericFiber.Opens := ⟨⋂ T ∈ R.powerset, Y.genericEnd (t T) ⁻¹' B,
    isOpen_biInter_finset fun T _ => hB.preimage (Y.genericEnd (t T)).continuous⟩
  refine ⟨W,Set.mem_iInter₂.mpr fun T hT => ?_,fun P hp hc T hT => ?_⟩
  · rw [Set.mem_preimage,ht T (Finset.mem_powerset.mp hT)]
    exact Set.mem_iInter₂.mpr hxV
  · have hs := (specializes_iff_mem_closure.mpr hc).map (Y.genericEnd (t T)).continuous
    rw [ht T hT] at hs
    have hb : Y.genericEnd (t T) (Y.supportPoint P) ∈ B :=
      Set.mem_iInter₂.mp hp T (Finset.mem_powerset.mpr hT)
    dsimp only
    rw [Y.supportPoint_act]
    exact ⟨hs.mem_closure,fun r hr => ⟨V r,Set.mem_iInter₂.mp hb r (hT hr),hV r (hT hr)⟩⟩

#print axioms eventually_transient_placesAbove
#print axioms exists_transient_product_open
end TorsionFields.Geometry.Model
