import Research.Geometry.CMReflexDiagonal
import Research.Geometry.DiagonalFromUnits

/-! The global scalar on principal finite idèles and its archimedean sizes. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex TorsionFields.Rigidity.CM
open scoped Classical NumberField ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (B : Row K)

private lemma exists_principalNorm (x : Kˣ) : ∃ y : (field B)ˣ,
    Units.map (field B).val.toMonoidHom y = principalWeight id (indicator B) x ∧
    finiteNorm B (IdeleGroup.principalIdele K x).2 = (IdeleGroup.principalIdele (field B) y).2 := by
  rw [← ideleNorm_finite, ← at_eq_diag_iff]
  intro q
  rw [ideleNorm_val, weightNorm_principal_finite B _ x rfl]

/-- The reflex norm on field units, characterized by its value in `ℂ`. -/
def principalNorm : Kˣ →* (field B)ˣ :=
  MonoidHom.mk' (fun x => (exists_principalNorm B x).choose) fun x y => by
    apply Units.map_injective (f := (field B).val.toMonoidHom) (field B).val.injective
    rw [map_mul (Units.map (field B).val.toMonoidHom), (exists_principalNorm B (x * y)).choose_spec.1,
      (exists_principalNorm B x).choose_spec.1, (exists_principalNorm B y).choose_spec.1, map_mul]

lemma finiteNorm_principal (x : Kˣ) :
    finiteNorm B (IdeleGroup.principalIdele K x).2 =
      (IdeleGroup.principalIdele (field B) (principalNorm B x)).2 :=
  (exists_principalNorm B x).choose_spec.2

/-- The product formula at each coordinate, not just the distinguished one. -/
theorem principalNorm_at (i : Emb (field B)) (x : Kˣ) :
    i (principalNorm B x).val = ∏ τ ∈ (embEquiv B i).val.toFinset, τ x.val := by
  let q := RayClass.rationalPrime ⟨2,Nat.prime_two⟩
  have he := (at_eq_diag_iff i (ideleNorm B (IdeleGroup.principalIdele K x))
    (Units.map i.toMonoidHom (principalNorm B x))).mpr
    ⟨principalNorm B x, rfl, (ideleNorm_finite B _).trans (finiteNorm_principal B x)⟩ q
  rw [ideleNorm_at, weightNorm_principal_finite _ _ x rfl] at he
  refine (congrArg Units.val (diag_injective q he).symm).trans ?_
  rw [principalWeight_val]
  have hs : (embEquiv B i).val.toFinset =
      Finset.univ.filter (fun τ => τ ∈ (embEquiv B i).val) := by ext; simp
  rw [hs, Finset.prod_filter]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ (embEquiv B i).val <;> simp [indicator,h]

theorem principalNorm_val (x : Kˣ) :
    (field B).val (principalNorm B x).val = ∏ τ ∈ B.toFinset, τ x.val := by
  rw [principalNorm_at, embEquiv_val]

variable {B}

/-- Conjugate rows partition *all* source embeddings. -/
theorem principalNorm_mul_conj (hB : HalfRow B) (i : Emb (field B)) (x : Kˣ) :
    i (principalNorm B x).val * conj (i (principalNorm B x).val) = (Algebra.norm ℚ x.val : ℂ) := by
  change i (principalNorm B x).val * (cc • i) (principalNorm B x).val =
    algebraMap ℚ ℂ (Algebra.norm ℚ x.val)
  rw [principalNorm_at, principalNorm_at, embEquiv_cc hB, Set.toFinset_compl,
    Finset.prod_mul_prod_compl, Algebra.norm_eq_prod_embeddings]

theorem norm_principalNorm_sq (hB : HalfRow B) (i : Emb (field B)) (x : Kˣ) :
    ‖i (principalNorm B x).val‖ ^ 2 = |(Algebra.norm ℚ x.val : ℝ)| := by
  rw [sq]
  simpa only [norm_mul, Complex.norm_conj, Complex.norm_ratCast] using
    congrArg (‖·‖) (principalNorm_mul_conj hB i x)

theorem infinitePlace_principalNorm_sq (hB : HalfRow B) (w : NumberField.InfinitePlace (field B))
    (x : Kˣ) : w (principalNorm B x).val ^ 2 = |(Algebra.norm ℚ x.val : ℝ)| := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq]
  exact norm_principalNorm_sq hB w.embedding.toRatAlgHom x

#print axioms finiteNorm_principal
#print axioms principalNorm_val
#print axioms principalNorm_at
#print axioms principalNorm_mul_conj
#print axioms norm_principalNorm_sq
#print axioms infinitePlace_principalNorm_sq
end TorsionFields.Geometry.CMModel
