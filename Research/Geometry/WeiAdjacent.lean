import Research.Geometry.WeiBase
import Research.Geometry.CMReflexDiagonal

/-! Dividing the diagonal identities for two adjacent CM types. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- Exchange just the pair of embeddings containing `i`. -/
theorem exists_adjacent (i : Emb K) :
    ∃ B C : Row K, HalfRow B ∧ HalfRow C ∧
      indicator B - indicator C = Pi.single i 1 - Pi.single (cc • i) 1 := by
  obtain ⟨C, hC, hi⟩ : ∃ C : Row K, IsHalf (cc • ·) C ∧ i ∉ C := by
    obtain ⟨D, hD⟩ := exists_halfRow K
    by_cases h : i ∈ D
    · exact ⟨Dᶜ, hD.isHalf.compl, not_not.mpr h⟩
    · exact ⟨D, hD.isHalf, h⟩
  have hc : Function.Involutive (fun j : Emb K => cc • j) := fun j => by
    simp only [← mul_smul, cc_mul, one_smul]
  have hne : cc • i ≠ i := hC.free i
  have hci : cc • i ∈ C := (hC i).mpr hi
  refine ⟨insert i (C \ {cc • i}), C, (halfRow_iff_isHalf _).mpr ?_,
    (halfRow_iff_isHalf _).mpr hC, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j; simp [hne]
    by_cases h' : j = cc • i
    · subst j; simp [hc i, hne]
    simp [hc.eq_iff, hc i, h, h', hC j]
  · funext j
    by_cases h : j = i
    · subst j; simp [indicator, hi, hne.symm]
    by_cases h' : j = cc • i
    · subst j; simp [indicator, hci, hne]
    simp [indicator, h, h']

/-- The idelic conjugation acts on the second factor of each rational-place block.
Evaluation at `i` therefore becomes evaluation at the conjugate embedding. -/
theorem atEmbedding_bar (v : Place ℚ) (i : Emb K) (t : IdeleGroup K) :
    atEmbedding v i (component K v (bar K t)) =
      atEmbedding v (cc • i) (component K v t) := by
  let σ := (IsCMField.complexConj K).restrictScalars ℚ
  let e := relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K)
  have he : e.symm (bar K t) = σ • e.symm t := by
    rw [MulEquiv.symm_apply_eq]
    exact ((relativeIdeleBaseChangeMulEquiv_smul_congr σ (e.symm t)).trans
      (congrArg (ideleCongr σ) (e.apply_symm_apply t))).symm
  change atEmbedding v i (RelativeIdeleGroup.finiteComponent v (e.symm (bar K t))) =
    atEmbedding v (cc • i) (RelativeIdeleGroup.finiteComponent v (e.symm t))
  rw [he, RelativeIdeleGroup.finiteComponent_smul]
  apply Units.ext
  have hσ : i.comp σ.toAlgHom = cc • i :=
    AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj K i.toRingHom x
  let f := AlgHom.id ℚ (v.adicCompletion ℚ)
  have h := Algebra.TensorProduct.map_comp f f i σ.toAlgHom
  rw [hσ] at h
  exact DFunLike.congr_fun h.symm (component K v t).val

/-- Dividing two adjacent rows isolates one coordinate of `t / bar K t`.
The common complex scalar descends through that embedding to a single element of `Kˣ`. -/
theorem exists_principal_div_bar_of_adjacent {i : Emb K} {B C : Row K} {t : IdeleGroup K}
    (h : indicator B - indicator C = Pi.single i 1 - Pi.single (cc • i) 1)
    (hB : t ∈ diagonal (indicator B)) (hC : t ∈ diagonal (indicator C)) :
    ∃ b : Kˣ, (t / bar K t).2 = (IdeleGroup.principalIdele K b).2 := by
  obtain ⟨x, hx⟩ := hB
  obtain ⟨y, hy⟩ := hC
  have he (v : Place ℚ) : atEmbedding v i (component K v (t / bar K t)) = diag v (x / y) := by
    let z := fun j : Emb K => atEmbedding v j (component K v t)
    have hs (j : Emb K) : character z (Pi.single j 1) = z j := by
      rw [character, Fintype.prod_eq_single j, Pi.single_eq_same, zpow_one]
      intro k hk
      rw [Pi.single_eq_of_ne hk, zpow_zero]
    rw [map_div, map_div, atEmbedding_bar, map_div, ← hx, ← hy]
    change z i / z (cc • i) = character z (indicator B) / character z (indicator C)
    rw [← character_sub, h, character_sub, hs, hs]
  obtain ⟨b, _, hb⟩ := (CMReflex.at_eq_diag_iff i _ _).mp he
  exact ⟨b, hb⟩

#print axioms exists_adjacent
#print axioms atEmbedding_bar
#print axioms exists_principal_div_bar_of_adjacent

end TorsionFields.Geometry.Wei
