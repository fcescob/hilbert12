import Research.Geometry.CMCertificate
import Research.Geometry.DiagonalKernel

/-! Multiplicativity of the balanced correction and its kernel on principal idèles. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex TorsionFields.Rigidity.CM
open scoped Classical

lemma Balanced.inv {E : Type} [Field E] [NumberField E] {a : Eˣ} (ha : Balanced a) :
    Balanced a⁻¹ := by
  simpa only [one_div] using Balanced.one.div ha

variable {K : Type} [Field K] [NumberField K] {B : Row K}

/-- If the finite norm is principal, its generator has constant absolute value.
The same global diagonal witness works at all rational primes. The conjugate
pair identity for its translates needs no integrality of either idèle. -/
theorem balanced_of_finiteNorm_eq_principal (hB : HalfRow B) {t : FiniteIdeleGroup K}
    {a : (field B)ˣ} (ha : finiteNorm B t = (IdeleGroup.principalIdele (field B) a).2) :
    Balanced a := by
  let b := Units.map (field B).val.toMonoidHom a
  have hw (v : Place ℚ) : weightNorm (indicator B) v (1, t) = diag v b := by
    rw [← ideleNorm_val]
    exact (at_eq_diag_iff (field B).val (ideleNorm B (1, t)) b).mpr
      ⟨a, rfl, (ideleNorm_finite B _).trans ha⟩ v
  have hn (i : Emb (field B)) : ‖i a.val‖ = ‖b.val‖ := by
    obtain ⟨g, hg⟩ := exists_complex_aut_between (field B).val i
    rw [← hg]
    exact DiagonalKernel.witness_norm_conjugate (.inr hB) hw g
  exact fun i j ↦ (hn i).trans (hn j).symm

variable [Algebra K ℂ] {γ δ : Gal(ℂ/K)} {x y : FiniteIdeleGroup (field B)}

/-- The arithmetic reciprocity lift gives an uncorrected representative. -/
theorem corrects_finiteNorm (B : Row K) {t : IdeleGroup K}
    (ht : recK K t = γ.restrictNormal (KAb K)) : Corrects B γ (finiteNorm B t.2) :=
  ⟨t, 1, ht, Balanced.one, by rw [map_one, Prod.snd_one, mul_one]⟩

lemma Corrects.one (B : Row K) : Corrects B 1 1 := by
  have h : recK K 1 = (1 : Gal(ℂ/K)).restrictNormal (KAb K) :=
    (map_one (recK K)).trans (map_one (AlgEquiv.restrictNormalHom (KAb K))).symm
  simpa only [Prod.snd_one, map_one] using corrects_finiteNorm B h

lemma Corrects.mul (hx : Corrects B γ x) (hy : Corrects B δ y) :
    Corrects B (γ * δ) (x * y) := by
  obtain ⟨s, a, hs, ha, rfl⟩ := hx
  obtain ⟨t, b, ht, hb, rfl⟩ := hy
  refine ⟨s * t, a * b, ?_, ha.mul hb, ?_⟩
  · rw [map_mul, hs, ht]
    exact (map_mul (AlgEquiv.restrictNormalHom (KAb K)) γ δ).symm
  · rw [Prod.snd_mul, map_mul, map_mul, Prod.snd_mul, mul_mul_mul_comm]

lemma Corrects.inv (hx : Corrects B γ x) : Corrects B γ⁻¹ x⁻¹ := by
  obtain ⟨t, a, ht, ha, rfl⟩ := hx
  refine ⟨t⁻¹, a⁻¹, ?_, ha.inv, ?_⟩
  · rw [map_inv, ht]
    exact (map_inv (AlgEquiv.restrictNormalHom (KAb K)) γ).symm
  · rw [Prod.snd_inv, map_inv, map_inv, Prod.snd_inv, mul_inv]

lemma Corrects.div (hx : Corrects B γ x) (hy : Corrects B δ y) :
    Corrects B (γ / δ) (x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul hy.inv

lemma Corrects.pow (hx : Corrects B γ x) (n : ℕ) : Corrects B (γ ^ n) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Corrects.one B
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

lemma Corrects.of_restrict_eq (hx : Corrects B γ x)
    (he : γ.restrictNormal (KAb K) = δ.restrictNormal (KAb K)) : Corrects B δ x := by
  rwa [Corrects, ← he]

/-- When the corrected multiplier is global, the original finite norm is the
quotient of two global elements. This implication does not need a half row. -/
private lemma principal_witness (hx : Corrects B γ x) {a : (field B)ˣ}
    (ha : x = (IdeleGroup.principalIdele (field B) a).2) :
    ∃ (t : IdeleGroup K) (b : (field B)ˣ), recK K t = γ.restrictNormal (KAb K) ∧
      Balanced b ∧ finiteNorm B t.2 = (IdeleGroup.principalIdele (field B) (a / b)).2 := by
  obtain ⟨t, b, ht, hb, he⟩ := hx
  refine ⟨t, b, ht, hb, ?_⟩
  rw [map_div, Prod.snd_div, ← ha, he, mul_div_cancel_right]

theorem Corrects.exists_diagonal_of_principal (hx : Corrects B γ x) {a : (field B)ˣ}
    (ha : x = (IdeleGroup.principalIdele (field B) a).2) :
    ∃ t, recK K t = γ.restrictNormal (KAb K) ∧ t ∈ diagonal (indicator B) := by
  obtain ⟨t, b, ht, _, he⟩ := principal_witness hx ha
  exact ⟨t, ht, (mem_diagonal_iff B t).mpr ⟨a / b, he⟩⟩

theorem Corrects.exists_diagonal (hx : Corrects B γ 1) :
    ∃ t, recK K t = γ.restrictNormal (KAb K) ∧ t ∈ diagonal (indicator B) :=
  hx.exists_diagonal_of_principal (a := 1) (by rw [map_one, Prod.snd_one])

/-- A global corrected multiplier must itself be balanced. Conversely, when the
reciprocity class is diagonal, every balanced global multiplier is possible. -/
theorem corrects_principal_iff (hB : HalfRow B) (γ : Gal(ℂ/K)) (a : (field B)ˣ) :
    Corrects B γ (IdeleGroup.principalIdele (field B) a).2 ↔
      Balanced a ∧ ∃ t, recK K t = γ.restrictNormal (KAb K) ∧ t ∈ diagonal (indicator B) := by
  constructor
  · intro hx
    obtain ⟨t, b, ht, hb, he⟩ := principal_witness hx (a := a) rfl
    refine ⟨?_, t, ht, (mem_diagonal_iff B t).mpr ⟨a / b, he⟩⟩
    simpa only [div_mul_cancel] using (balanced_of_finiteNorm_eq_principal hB he).mul hb
  · rintro ⟨ha, t, ht, hd⟩
    obtain ⟨b, hb⟩ := (mem_diagonal_iff B t).mp hd
    refine ⟨t, a / b, ht, ha.div (balanced_of_finiteNorm_eq_principal hB hb), ?_⟩
    rw [hb, map_div, Prod.snd_div, mul_comm, div_mul_cancel]

/-- The kernel of the corrected norm is exactly the reciprocity image of the
coherent diagonal, even for nonprincipal input idèles. -/
theorem corrects_one_iff (hB : HalfRow B) (γ : Gal(ℂ/K)) :
    Corrects B γ 1 ↔ ∃ t, recK K t = γ.restrictNormal (KAb K) ∧ t ∈ diagonal (indicator B) := by
  simpa only [map_one, Prod.snd_one, Balanced.one, true_and] using corrects_principal_iff hB γ 1

/-- Diagonal membership holds for every idèle representing the same reciprocity
class, not just for the witness used in the correction. -/
theorem Corrects.mem_diagonal_of_principal (hx : Corrects B γ x) (hB : HalfRow B)
    {a : (field B)ˣ} (ha : x = (IdeleGroup.principalIdele (field B) a).2) {t : IdeleGroup K}
    (ht : recK K t = γ.restrictNormal (KAb K)) : t ∈ diagonal (indicator B) := by
  obtain ⟨s, hs, hdiag⟩ := hx.exists_diagonal_of_principal ha
  rw [← recK_fixes_rowField_iff (.inr hB), ht, ← hs]
  exact (recK_fixes_rowField_iff (.inr hB) s).mpr hdiag

theorem corrects_one_iff_mem_diagonal (hB : HalfRow B) {t : IdeleGroup K}
    (ht : recK K t = γ.restrictNormal (KAb K)) :
    Corrects B γ 1 ↔ t ∈ diagonal (indicator B) := by
  refine ⟨fun hx ↦ hx.mem_diagonal_of_principal hB (a := 1) ?_ ht,
    fun hd ↦ (corrects_one_iff hB γ).mpr ⟨t, ht, hd⟩⟩
  rw [map_one, Prod.snd_one]

#print axioms balanced_of_finiteNorm_eq_principal
#print axioms corrects_finiteNorm
#print axioms Corrects.one
#print axioms Corrects.mul
#print axioms Corrects.inv
#print axioms Corrects.div
#print axioms Corrects.pow
#print axioms Corrects.of_restrict_eq
#print axioms Corrects.exists_diagonal_of_principal
#print axioms Corrects.exists_diagonal
#print axioms corrects_principal_iff
#print axioms corrects_one_iff
#print axioms Corrects.mem_diagonal_of_principal
#print axioms corrects_one_iff_mem_diagonal
end TorsionFields.Geometry.CMModel
