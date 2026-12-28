import Research.Combined.AnalyticKernel

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 IntermediateField
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K} {z : ℂ}
    {m : Modulus K}

lemma separates_iff_free (hz : z ∈ KAb K) :
    Separates m z ↔ ∀ g : Gal(ray m/K), g (tracePoint (ray m) z) = tracePoint (ray m) z → g = 1 := by
  have one : beam m z 1 = tracePoint (ray m) z := by
    simpa [projected] using beam_eq hz (1 : PrimeTo m)
  constructor
  · intro h g hg
    obtain ⟨c,rfl⟩ := ((cft K).artinEquiv m).surjective g
    obtain ⟨a,rfl⟩ := idealClass_surjective_exact m c
    have he := (sameRay_iff a 1).mp (h a.val a.property
      ((beam_eq hz a).trans ((congrArg Subtype.val hg).trans one.symm)))
    rw [he,map_one,map_one]
  · intro h I hi he
    let a : PrimeTo m := ⟨I,hi⟩
    have heq : (cft K).artinEquiv m (idealClass m a) = 1 :=
      h ((cft K).artin m a) (Subtype.ext ((beam_eq hz a).symm.trans (he.trans one)))
    apply (sameRay_iff a 1).mpr
    exact ((cft K).artinEquiv m).injective (by rw [heq,map_one,map_one])

/-- The arithmetic test is equivalent to exact generation, at any level. -/
theorem separates_iff (hz : z ∈ KAb K) :
    Separates m z ↔ K⟮(tracePoint (ray m) z : ℂ)⟯ = ray m := by
  rw [separates_iff_free hz]
  let t := tracePoint (ray m) z
  constructor
  · intro h
    let U := K⟮t⟯
    have : Subsingleton Gal(ray m/U) := by
      have he (σ : Gal(ray m/U)) : σ = 1 := by
        have hs := h (σ.restrictScalars K) (σ.commutes (⟨t,mem_adjoin_simple_self K t⟩ : U))
        exact AlgEquiv.ext fun a => DFunLike.congr_fun hs a
      exact ⟨fun a b => (he a).trans (he b).symm⟩
    have htop : U = ⊤ := by
      rw [← finrank_eq_one_iff_eq_top, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_one_iff_unique]
      constructor <;> infer_instance
    rw [← lift_adjoin_simple K (ray m) t]
    change lift U = ray m
    rw [htop,lift_top]
  · intro hi g hg
    obtain ⟨σ,rfl⟩ := complex_restrict_surjective (ray m) g
    have hσ : σ (t:ℂ) = t :=
      (AlgEquiv.restrictNormalHom_apply (ray m) σ t).symm.trans (congrArg Subtype.val hg)
    have hfix : ∀ a ∈ K⟮(t:ℂ)⟯, σ a = a := equal_on_adjoin (τ := 1) (by rintro _ rfl; exact hσ)
    exact (AlgEquiv.restrictNormal_eq_one_iff _ _).mpr (hi ▸ hfix)

/-- This is why the least search is total: all sufficiently large input orders pass. -/
theorem eventually_separates (h : Good x) (m : Modulus K) :
    ∃ B, ∀ n ≥ B, Separates m (samples x n) := by
  obtain ⟨B,hB⟩ := (((specialization x h.1 h.2.1).unrestricted h).all_targets (ray m)).all_large
  refine ⟨B,fun n hn => (separates_iff (samples_mem h n)).mpr ?_⟩
  exact (hB (n+1) (hn.trans (Nat.le_succ n)) _ (principal_primitive (n+1))).2.2 1

/-- Used only for the proof of correctness; not the recipe's input. -/
def seed (x : K) (m : Modulus K) : ray m :=
  tracePoint (ray m) (samples x (firstLevel (samples x) m))

theorem seed_primitive (h : Good x) (m : Modulus K) : K⟮(seed x m : ℂ)⟯ = ray m := by
  obtain ⟨B,hB⟩ := eventually_separates h m
  exact (separates_iff (samples_mem h _)).mp
    (least_spec (p := fun j => Separates m (samples x j)) ⟨B,hB B le_rfl⟩)

theorem selected_artin (h : Good x) (a : PrimeTo m) :
    selected (samples x) m a.val = ((cft K).artinEquiv m (idealClass m a) (seed x m) : ℂ) :=
  beam_eq (samples_mem h _) a

end TorsionFields.Combined
