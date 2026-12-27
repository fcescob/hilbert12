import Universal.Spectrum

/-! Fourier inversion and complete normality of the normalized trace. -/

noncomputable section
namespace TorsionFields
open Finset IntermediateField
open scoped Classical IsMulCommutative

section Fourier
variable {R G : Type} [CommGroup R] [CommGroup G] [Fintype R] [Fintype G]

private def asHom (χ : AddChar (Additive R) ℂ) : R →* ℂ := χ.toMonoidHom

private lemma sum_asHom (r : R) :
    ∑ χ : AddChar (Additive R) ℂ, asHom χ r = if r = 1 then (Fintype.card R : ℂ) else 0 := by
  simpa only [Fintype.card_additive, ofMul_eq_zero] using!
    AddChar.sum_apply_eq_ite (Additive.ofMul r)

private lemma inversion (f : R → ℂ) (r : R) :
    f r = ∑ χ : AddChar (Additive R) ℂ, coeff f (asHom χ) * asHom χ r := by
  simp only [coeff, div_mul_eq_mul_div, sum_mul, mul_assoc, ← map_mul]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, sum_asHom, inv_mul_eq_one, mul_ite, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ _),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The character sum on the ambient group restricts to a multiple of the delta
function. Its resolvent at every subgroup character is therefore nonzero. -/
private lemma extend_character (i : G →* R) (hi : Function.Injective i) (ψ : G →* ℂ) :
    ∃ χ : AddChar (Additive R) ℂ, (asHom χ).comp i = ψ := by
  let δ : G → ℂ := fun g => if g = 1 then (Fintype.card R : ℂ) else 0
  have hexp (g : G) : δ g = ∑ χ : AddChar (Additive R) ℂ, (1 : ℂ) * (asHom χ).comp i g := by
    simp only [δ, one_mul, MonoidHom.comp_apply, sum_asHom, map_eq_one_iff _ hi]
  have h := Hilbert12.resolvent_expansion (χ := fun χ => (asHom χ).comp i)
    (c := fun _ => 1) hexp ψ
  by_contra! hmiss
  simp [Hilbert12.resolvent, δ, ite_mul, hmiss, Fintype.card_ne_zero] at h

private lemma restricted_orbit {f : R → ℂ} (hf : Positive f) (i : G →* R)
    (hi : Function.Injective i) {E F : Type} [Field E] [Field F] [Algebra E F] [Algebra E ℂ]
    (j : F →ₐ[E] ℂ) (σ : G →* Gal(F/E)) (y : F) (hy : ∀ g, j (σ g y) = f (i g)) :
    LinearIndependent E (fun g => σ g y) := by
  refine (Hilbert12.linearIndependent_fibreMean_orbit (π := MonoidHom.id G)
    (f := fun g => f (i g)) (χ := fun χ => (asHom χ).comp i)
    (c := fun χ => coeff f (asHom χ)) (fun g => inversion f (i g))
    (fun χ => hf (asHom χ)) ?_ j σ y ?_).1
  · intro ψ
    exact extend_character i hi (ψ.comp (MonoidHom.id G))
  · intro g
    simp [Hilbert12.fibreMean, hy]

end Fourier

variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  [FiniteDimensional K L] [IsAbelianGalois K L] {z : ℂ}

theorem Positive.completelyNormal (hp : Positive (projected L z)) :
    CompletelyNormal L (tracePoint L z) := by
  intro E
  let : Algebra E ℂ := (L.val.toRingHom.comp (algebraMap E L)).toAlgebra
  let j : L →ₐ[E] ℂ := { L.val.toRingHom with commutes' := fun _ => rfl }
  have hlin : LinearIndependent E (fun g : Gal(L/E) => g (tracePoint L z)) :=
    restricted_orbit hp (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K)
      j (MonoidHom.id Gal(L/E)) (tracePoint L z) (fun _ => rfl)
  have hcard : Fintype.card Gal(L/E) = Module.finrank E L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hlin hcard,
    fun g => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) g⟩

/-- An automorphism fixing a conjugate fixes the original element by commutativity.
Independence of the orbit over the field of that conjugate forces degree one. -/
theorem CompletelyNormal.adjoin_conjugate {y : L} (hy : CompletelyNormal L y) (g : Gal(L/K)) :
    IntermediateField.adjoin K {(g y : ℂ)} = L := by
  let E := K⟮g y⟯
  obtain ⟨b, hb⟩ := hy E
  have fix (h : Gal(L/E)) : h y = y := by
    apply g.injective
    change (g * h.restrictScalars K) y = g y
    rw [mul_comm]
    exact h.commutes ⟨g y, mem_adjoin_simple_self K _⟩
  have : Subsingleton Gal(L/E) :=
    ⟨fun a c => b.injective (by rw [hb, hb, fix a, fix c])⟩
  have htop : E = ⊤ := by
    rw [← finrank_eq_one_iff_eq_top, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_one_iff_unique]
    constructor <;> infer_instance
  rw [← lift_adjoin_simple K L (g y)]
  change lift E = L
  rw [htop, lift_top]

theorem Positive.adjoin_projected (hp : Positive (projected L z)) (g : Gal(L/K)) :
    IntermediateField.adjoin K {projected L z g} = L :=
  hp.completelyNormal.adjoin_conjugate g

end TorsionFields
