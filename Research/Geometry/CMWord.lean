import Research.Geometry.CMActsMul
import Research.Geometry.CMCertificateArithmetic
import Research.Geometry.CMCertificateBound
import Research.Geometry.CMFrobWord
import Research.Geometry.CMFrobCertificate

/-! Multiplicative closure of certified Frobenius actions. A comparison is
never normalized by declaring it to be an action of the finite Galois group. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex Filter
open scoped Classical
set_option maxHeartbeats 800000

variable {K E : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel E L L.val.toRingHom} {C : Comparisons K G}
  {γ δ : Gal(ℂ/K)} {x y : FiniteIdeleGroup E} {m n : ℕ}

namespace Comparisons

lemma Word.mul (h : C.Word γ m x) (h' : C.Word δ n y) : C.Word (γ*δ) (m*n) (x*y) := by
  obtain ⟨hx,a,ha,A,hA⟩ := h
  obtain ⟨hy,b,hb,B,hB⟩ := h'
  let σ := γ.restrictNormal L
  let τ := δ.restrictNormal L
  have hd : (C.defect σ τ).val ^ Fintype.card Gal(L/K) * (C.returnFactor (σ*τ) : E) =
      (C.returnFactor σ : E) * (C.returnFactor τ : E) := by
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,toUnit_val] using
      congrArg Units.val (C.defect_pow σ τ)
  have AB := A.mul B hd
  obtain ⟨c,hc,he⟩ := AB.exists_toUnit Fintype.card_pos (hx.mul hy)
  have hr : (c : E) * (C.defect σ τ).val = (a : E) * (b : E) := by
    change (toUnit c hc * C.defect σ τ).val = (toUnit a ha * toUnit b hb).val
    rw [he,div_mul_cancel]
  have hσ : (γ*δ).restrictNormal L = σ*τ := map_mul (AlgEquiv.restrictNormalHom L) γ δ
  exact ⟨hx.mul hy,c,hc,by rw [hσ,he]; exact AB,hA.mul hB hr⟩

lemma word_one (C : Comparisons K G) : C.Word 1 1 1 := by
  have h := C.back_linear 1
  rw [inv_one,baseAut_one] at h
  obtain ⟨a,ha,_⟩ := G.exists_unique_scalar h
  have hn := G.mulMap_ne_zero_of_epi (a := a) (by rw [← ha]; exact C.back_epi 1)
  have hp (k : ℕ) : End.of (C.back 1)^k = G.mulMap (a^k) := by
    induction k with
    | zero => rw [pow_zero,End.one_def,pow_zero,G.mulMap_one]
    | succ k ih =>
      rw [pow_succ,End.mul_def,ih,pow_succ',G.mulMap_mul]
      exact congrArg (· ≫ G.mulMap (a^k)) ha
  have he := G.mulMap_injective ((hp _).symm.trans (C.returnFactor_spec 1))
  refine ⟨.one,a,hn,⟨1,?_,by rw [map_one,map_one,one_pow],.one⟩,.one ha⟩
  rw [show (1 : Gal(ℂ/K)).restrictNormal L = 1 from map_one (AlgEquiv.restrictNormalHom L),
    Units.val_one,mul_one,← he,toUnit_val]
  exact (map_pow (algebraMap (𝓞 E) E) a _).symm

end Comparisons

/-- The order on the Frobenius letters matters in the coefficient and
torsion fields, but not in the associated ideal or its reflex norm. -/
theorem word_list {B : Row K} (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ (G : GoodModel (field B) L L.val.toRingHom) (C : Comparisons K G), G.HasGenericLine →
      ∃ S : Set (Place K), S.Finite ∧ ∀ l : List (FrobLetter K), (∀ e ∈ l, e.v ∉ S) →
        C.Word (l.map FrobLetter.δ).prod (l.map fun e => norm e.v).prod
          (finiteNorm B (idealIdele K (l.map fun e => primeId e.v).prod).2) := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G C line
  have good := eventually_word_of_absoluteFrobAt hB G C line
  refine ⟨_,eventually_cofinite.mp good,fun l hl => ?_⟩
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,map_one,Prod.snd_one]
    exact C.word_one
  | cons e l ih =>
    have hp : Fact (norm e.v).Prime := ⟨e.prime⟩
    have h₁ := (Classical.not_not.mp (hl e List.mem_cons_self)) e.V e.δ e.center e.frob
    simp only [List.map_cons,List.prod_cons,map_mul,Prod.snd_mul,idealIdele_primeId]
    exact h₁.mul (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))

#print axioms Comparisons.Word.mul
#print axioms Comparisons.word_one
#print axioms word_list
end TorsionFields.Geometry.CMModel
