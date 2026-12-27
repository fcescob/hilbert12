import Research.Geometry.Statement

/-! Passing between a finite relative degree, a finite abelian factor over the
original base, and tests on idèles. All fields are subfields of one copy of ℂ. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]
variable {A B C : IntermediateField K ℂ}

/-- The extension `A B / B` is finite. Neither `A ≤ B` nor `B ≤ A` is assumed. -/
def FiniteOver (A B : IntermediateField K ℂ) : Prop :=
  FiniteDimensional B (adjoin B (A : Set ℂ))

lemma restrict_adjoin_field (B A : IntermediateField K ℂ) :
    (adjoin B (A : Set ℂ)).restrictScalars K = B ⊔ A := by
  rw [restrictScalars_adjoin_eq_sup,adjoin_self]

lemma FiniteOver.of_le (h : A ≤ B) : FiniteOver A B := by
  have hbot : adjoin B (A : Set ℂ) = ⊥ := by
    apply bot_unique
    exact adjoin_le_iff.mpr fun x hx => (mem_bot).mpr ⟨⟨x,h hx⟩,rfl⟩
  rw [FiniteOver,hbot]
  infer_instance

lemma FiniteOver.mono (h : FiniteOver A B) (h' : C ≤ A) : FiniteOver C B := by
  let f := inclusion (adjoin.mono B _ _ (show (C : Set ℂ) ⊆ A from h'))
  unfold FiniteOver at h ⊢
  exact FiniteDimensional.of_injective f.toLinearMap f.injective

lemma FiniteOver.of_le_sup (H : IntermediateField K ℂ) [FiniteDimensional K H] (h : A ≤ H ⊔ B) :
    FiniteOver A B := by
  have : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K H
  have he : K⟮(x : ℂ)⟯ = H := by rw [← lift_adjoin_simple,hx,lift_top]
  have he' : adjoin B ((H ⊔ B : IntermediateField K ℂ) : Set ℂ) = B⟮(x : ℂ)⟯ := by
    apply restrictScalars_injective K
    rw [restrict_adjoin_field,restrictScalars_adjoin_eq_sup,he,sup_comm H,sup_left_idem]
  have hfin : FiniteOver (H ⊔ B) B := by
    rw [FiniteOver,he']
    have hi : IsIntegral K (x : ℂ) := isIntegral_iff.mp (Algebra.IsIntegral.isIntegral x)
    exact adjoin.finiteDimensional hi.tower_top
  exact hfin.mono h

/-- A single generator over the large field supplies a finite abelian factor
inside the compositum, not merely a finite field dominating it. -/
theorem FiniteOver.factor (h : FiniteOver A B) (ha : A ≤ KAb K) (hb : B ≤ KAb K) :
    ∃ H : IntermediateField K ℂ, FiniteDimensional K H ∧ IsAbelianGalois K H ∧
      A ⊔ B = H ⊔ B := by
  unfold FiniteOver at h
  let F := adjoin B (A : Set ℂ)
  obtain ⟨x,hx⟩ := Field.exists_primitive_element B F
  have hgen : B⟮(x : ℂ)⟯ = F := by rw [← lift_adjoin_simple,hx,lift_top]
  have he : A ⊔ B = K⟮(x : ℂ)⟯ ⊔ B := by
    rw [sup_comm A,sup_comm _ B,← restrictScalars_adjoin_eq_sup,hgen,restrict_adjoin_field]
  have hle : K⟮(x : ℂ)⟯ ≤ KAb K := le_sup_left.trans (he ▸ sup_le ha hb)
  have hi := abelian_algebraic (mem_KAb.mp (hle (mem_adjoin_simple_self K _)))
  exact ⟨_,adjoin.finiteDimensional hi.isIntegral,IsAbelianGalois.of_algHom (inclusion hle),he⟩

theorem FiniteOver.trans (h : FiniteOver A B) (h' : FiniteOver B C)
    (ha : A ≤ KAb K) (hb : B ≤ KAb K) (hc : C ≤ KAb K) : FiniteOver A C := by
  obtain ⟨H,_,_,he⟩ := h.factor ha hb
  obtain ⟨J,_,_,he'⟩ := h'.factor hb hc
  apply FiniteOver.of_le_sup (H ⊔ J)
  rw [sup_assoc,← he',← sup_assoc,← he]
  exact le_sup_of_le_left le_sup_left

/-- An automorphism of the maximal abelian extension fixes the elements of `A`. -/
def Fixes (σ : Gal(KAb K/K)) (A : IntermediateField K ℂ) : Prop :=
  ∀ x : KAb K, (x : ℂ) ∈ A → σ x = x

lemma Fixes.mono {σ : Gal(KAb K/K)} (h : Fixes σ A) (hle : B ≤ A) : Fixes σ B :=
  fun x hx => h x (hle hx)

lemma fixes_iff_le (σ : Gal(KAb K/K)) (ha : A ≤ KAb K) :
    Fixes σ A ↔ A ≤ lift (F := KAb K) (FixedBy.intermediateField K (KAb K) σ) := by
  constructor
  · intro h x hx
    exact ⟨⟨x,ha hx⟩,h _ hx,rfl⟩
  · intro h x hx
    exact (mem_lift x).mp (h hx)

lemma Fixes.sup {σ : Gal(KAb K/K)} (ha : A ≤ KAb K) (hb : B ≤ KAb K)
    (h : Fixes σ A) (h' : Fixes σ B) : Fixes σ (A ⊔ B) := by
  rw [fixes_iff_le σ (sup_le ha hb)]
  exact sup_le ((fixes_iff_le σ ha).mp h) ((fixes_iff_le σ hb).mp h')

variable [NumberField K]

theorem le_iff_recK_fixes (ha : A ≤ KAb K) (hb : B ≤ KAb K) :
    A ≤ B ↔ ∀ u : IdeleGroup K, Fixes (recK K u) B → Fixes (recK K u) A := by
  refine ⟨fun h _ h' => h'.mono h, fun h x hx => ?_⟩
  let y : KAb K := ⟨x,ha hx⟩
  suffices y ∈ restrict hb from (mem_restrict hb y).mp this
  rw [← InfiniteGalois.fixedField_fixingSubgroup (restrict hb),mem_fixedField_iff]
  intro σ hσ
  obtain ⟨u,rfl⟩ := recK_surjective σ
  exact h u (fun z hz => (mem_fixingSubgroup_iff _ _).mp hσ z ((mem_restrict hb z).mpr hz)) y hx

lemma rowField_le_KAb (B : Row K) : rowField B ≤ KAb K := lift_le _

lemma rowFields_le_KAb (S : Set (Row K)) : rowFields S ≤ KAb K :=
  iSup_le fun B => iSup_le fun _ => rowField_le_KAb B

lemma fixes_rowFields_iff (σ : Gal(KAb K/K)) (S : Set (Row K)) :
    Fixes σ (rowFields S) ↔ ∀ B ∈ S, Fixes σ (rowField B) := by
  rw [fixes_iff_le σ (rowFields_le_KAb _)]
  simp only [rowFields, iSup_le_iff, fixes_iff_le σ (rowField_le_KAb _)]

lemma Classified.le_KAb {d : ℕ} (h : Classified d A) : A ≤ KAb K := by
  obtain ⟨H,_,_,_,_,_,rfl⟩ := h
  exact sup_le (abelian_le_KAb H) (rowFields_le_KAb _)

/-- An equivalent statement of the positive-dimensional field constraint with
separate lower and upper bounds. -/
theorem classified_iff_bounds {d : ℕ} (ha : A ≤ KAb K) :
    Classified d A ↔ ∃ S : Set (Row K), S.Nonempty ∧ (∀ B ∈ S, Allowed d B) ∧
      rowFields S ≤ A ∧ FiniteOver A (rowFields S) := by
  constructor
  · rintro ⟨H,_,_,S,hs,hh,rfl⟩
    exact ⟨S,hs,hh,le_sup_right,FiniteOver.of_le_sup H le_rfl⟩
  · rintro ⟨S,hs,hh,hle,hfin⟩
    obtain ⟨H,hf,hg,he⟩ := hfin.factor ha (rowFields_le_KAb _)
    exact ⟨H,hf,hg,S,hs,hh,(sup_eq_left.mpr hle).symm.trans he⟩

#print axioms FiniteOver.factor
#print axioms le_iff_recK_fixes
#print axioms classified_iff_bounds
end TorsionFields.Geometry
