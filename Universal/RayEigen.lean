import Universal.Artin
import Universal.ShortEigen
import DivisionFrobenius.GalChar
import DivisionFrobenius.Rounding

/-! Small integral eigenvectors on the quotient field of a ray character. -/

noncomputable section
namespace TorsionFields.Budget
open Hilbert12 Module
open scoped TorsionFields.Ray

variable {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    (f : Modulus F) (χ : RayClass f →* ℂˣ) {r T : ℕ}

/-- Descend the character to its quotient field before taking the resolvent, so only
that field's relative degree and absolute discriminant enter the house bound. -/
theorem smallEigen_of_ray {n : ℕ} [NeZero n] (hχ : ∀ g, χ g ^ n = 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hF : ζ ∈ Set.range (algebraMap F ℂ))
    (hT : 0 < T) (hr : finrank F (quotientField f χ.ker) ≤ r)
    (hd : (NumberField.discr (quotientField f χ.ker)).natAbs ≤ T) :
    SmallEigen F r T (fun σ => (χ (Ray.classOf f σ) : ℂ)) := by
  let h := Ray.quotient_le f χ.ker
  let ψ := MonoidHom.liftOfSurjective (Ray.label h) (Ray.label_onto h)
    ⟨χ, (Ray.label_kernel f χ.ker).le⟩
  have hψ (g : RayClass f) : ψ (Ray.label h g) = χ g :=
    MonoidHom.liftOfRightInverse_comp_apply ..
  have he (σ : Gal(ℂ/F)) : χ (Ray.classOf f σ) = ψ (σ.restrictNormal (quotientField f χ.ker)) := by
    rw [← Ray.label_classOf h, hψ]
  simp_rw [he]
  refine smallEigen_of_houseBasis _ hT hr hd
    (DivisionFrobenius.Rounding.exists_independent_house_le _) ψ ?_
  intro σ g
  obtain ⟨a, rfl⟩ := Ray.label_onto h g
  rw [hψ]
  exact character_fixed_of_primitiveRoot hζ hF χ hχ σ a

/-- A quadratic ray character is the action on a bounded integral square root
of a nonzero ground-field element. -/
theorem quadraticEigen_of_ray (hχ : ∀ g, χ g ^ 2 = 1)
    (hT : 0 < T) (hr : finrank F (quotientField f χ.ker) ≤ r)
    (hd : (NumberField.discr (quotientField f χ.ker)).natAbs ≤ T) :
    ∃ (z : ℂ) (b : F), b ≠ 0 ∧ z ^ 2 = algebraMap F ℂ b ∧ IsIntegral ℤ z ∧
      (∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r : ℝ) * T) ∧
      ∀ σ : Gal(ℂ/F), (χ (Ray.classOf f σ) : ℂ) = σ z / z := by
  obtain ⟨z, hz, hi, hhouse, he⟩ := smallEigen_of_ray f χ hχ
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) ⟨-1, by rw [map_neg, map_one]⟩ hT hr hd
  have hsq : z ^ 2 ∈ (⊥ : IntermediateField F ℂ) := by
    refine (mem_iff_fixed_complex _ (hi.pow 2).tower_top.isAlgebraic).mpr fun σ _ => ?_
    rw [map_pow, he, mul_pow, ← Units.val_pow_eq_pow_val, hχ, Units.val_one, one_mul]
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hsq
  refine ⟨z, b, ?_, hb.symm, hi, hhouse, fun σ => (eq_div_iff hz).mpr (he σ).symm⟩
  rintro rfl
  exact pow_ne_zero 2 hz (hb.symm.trans (map_zero _))

end TorsionFields.Budget
