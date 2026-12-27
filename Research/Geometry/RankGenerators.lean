import Research.Geometry.RankGeneratorsPowers

/-! A graph of a continuous character on `k` principal units has `k` generators.
A nonzero character has a kernel parametrized by `k-1` integral coordinates:
solve for a coefficient of maximal norm, so all quotients remain integral. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

open PadicInt Multiplicative
open scoped Classical

variable {p k n : ℕ} [Fact p.Prime]

private def vectorExp (hp : 2 < p) (x : Fin k → ℤ_[p]) (i : Fin k) : U p :=
  principalEquiv hp (ofAdd (x i))

private lemma vectorExp_surj (hp : 2 < p) :
    Function.Surjective (vectorExp (k := k) hp) := by
  intro z
  refine ⟨fun i => ((principalEquiv hp).symm (z i)).toAdd, ?_⟩
  funext i
  exact (principalEquiv hp).apply_symm_apply _

private lemma vectorExp_add (hp : 2 < p) (x y : Fin k → ℤ_[p]) :
    vectorExp hp (x + y) = vectorExp hp x * vectorExp hp y := by
  funext i
  exact map_mul (principalEquiv hp) (ofAdd (x i)) (ofAdd (y i))

private lemma vectorExp_continuous (hp : 2 < p) : Continuous (vectorExp (k := k) hp) :=
  continuous_pi fun i => (principalEquiv hp).continuous_toFun.comp
    (continuous_ofAdd.comp (continuous_apply i))

private lemma natDense : DenseRange (fun a : Fin k → ℕ => fun i => (a i : ℤ_[p])) :=
  DenseRange.piMap (fun _ : Fin k => denseRange_natCast (p := p))

private lemma natDecomp (a : Fin k → ℕ) :
    (fun i => (a i : ℤ_[p])) = ∑ i, a i • (Pi.single i 1 : Fin k → ℤ_[p]) := by
  simp_rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
  exact (Finset.univ_sum_single _).symm

/-- The images of the standard basis vectors generate the continuous image,
using just nonnegative powers. -/
private theorem image_generated (F : (Fin k → ℤ_[p]) → Fin n → U p)
    (hF : Continuous F) (hadd : ∀ x y, F (x + y) = F x * F y) :
    ∃ g : Fin k → Fin n → ℤ_[p], Principal g ∧
      ∀ x, (fun j => (F x j).val.val) ∈ generated g := by
  let g := fun i j => (F (Pi.single i 1) j).val.val
  refine ⟨g, fun _ _ => U.principal _, fun x => ?_⟩
  have hc : Continuous (fun x j => (F x j).val.val) :=
    continuous_pi fun j => U.continuous_val.comp ((continuous_apply j).comp hF)
  refine natDense.induction_on x (isClosed_closure.preimage hc) ?_
  intro a
  apply subset_closure
  refine ⟨a, ?_⟩
  let f : Multiplicative (Fin k → ℤ_[p]) →* (Fin n → U p) :=
    MonoidHom.mk' (fun y => F y.toAdd) fun _ _ => hadd _ _
  let v : U p →* ℤ_[p] := (Units.coeHom _).comp (U p).subtype
  funext j
  change word g a j = v (f (ofAdd (fun i => (a i : ℤ_[p]))) j)
  rw [natDecomp, ofAdd_sum, map_prod, Finset.prod_apply, map_prod]
  unfold word
  apply Finset.prod_congr rfl
  intro i _
  rw [ofAdd_nsmul, map_pow, Pi.pow_apply, map_pow]
  rfl

/-- The character coordinate is placed first. -/
theorem graph_generated (hp : 2 < p) (χ : (Fin k → U p) →* U p) (hχ : Continuous χ) :
    ∃ g : Fin k → Fin (k + 1) → ℤ_[p], Principal g ∧
      ∀ z, (fun j => (Fin.cons (α := fun _ => ↥(U p)) (χ z) z j).val.val) ∈ generated g := by
  let F : (Fin k → ℤ_[p]) → Fin (k + 1) → U p := fun x =>
    Fin.cons (χ (vectorExp hp x)) (vectorExp hp x)
  have hc : Continuous F := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => exact hχ.comp (vectorExp_continuous hp)
    | succ i => exact (continuous_apply i).comp (vectorExp_continuous hp)
  have ha (x y) : F (x + y) = F x * F y := by
    funext j
    cases j using Fin.cases <;> simp [F, vectorExp_add]
  obtain ⟨g, hg, hall⟩ := image_generated F hc ha
  refine ⟨g, hg, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := vectorExp_surj hp z
  exact hall x

private lemma linear_formula (f : (Fin k → ℤ_[p]) →+ ℚ_[p]) (hf : Continuous f)
    (x : Fin k → ℤ_[p]) : f x = ∑ i, (x i : ℚ_[p]) * f (Pi.single i 1) := by
  have hc : Continuous (fun y : Fin k → ℤ_[p] => ∑ i, (y i : ℚ_[p]) * f (Pi.single i 1)) :=
    continuous_finsetSum _ fun i _ =>
      (isOpenEmbedding_coe.continuous.comp (continuous_apply i)).mul_const _
  refine natDense.induction_on x (isClosed_eq hf hc) ?_
  intro a
  change f (fun i => (a i : ℤ_[p])) = ∑ i, ((a i : ℤ_[p]) : ℚ_[p]) * f (Pi.single i 1)
  rw [natDecomp, map_sum]
  simp only [map_nsmul]
  simp only [nsmul_eq_mul, coe_natCast]

private lemma parametrize_kernel (f : (Fin k → ℤ_[p]) →+ ℚ_[p]) (hf : Continuous f)
    (hne : f ≠ 0) :
    ∃ G : (Fin (k - 1) → ℤ_[p]) →+ (Fin k → ℤ_[p]), Continuous G ∧
      ∀ x, f x = 0 → ∃ y, G y = x := by
  let a := fun i => f (Pi.single i 1)
  have hnonzero : ∃ j, a j ≠ 0 := by
    by_contra! h
    apply hne
    apply AddMonoidHom.ext
    intro x
    rw [linear_formula f hf, AddMonoidHom.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [show f (Pi.single i 1) = 0 from h i, mul_zero]
  obtain ⟨j, hj⟩ := hnonzero
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => ‖a l‖) Finset.univ_nonempty
    have hi0 : 0 < ‖a i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi j (Finset.mem_univ _))
    let b : Fin k → ℤ_[p] := fun l => ⟨-a (i.succAbove l) / a i, by
      rw [norm_div, norm_neg, div_le_one hi0]
      exact hi _ (Finset.mem_univ _)⟩
    have hb (l : Fin k) : (b l : ℚ_[p]) * a i = -a (i.succAbove l) :=
      div_mul_cancel₀ _ (norm_pos_iff.mp hi0)
    let G : (Fin k → ℤ_[p]) →+ (Fin (k + 1) → ℤ_[p]) :=
      AddMonoidHom.mk' (fun y => i.insertNth (∑ l, y l * b l) y) fun y z => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Fin.insertNth_add]
    refine ⟨G, ?_, ?_⟩
    · apply continuous_pi
      intro l
      change Continuous (fun y : Fin k → ℤ_[p] =>
        i.insertNth (α := fun _ => ℤ_[p]) (∑ t, y t * b t) y l)
      induction l using Fin.succAboveCases i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_finsetSum _ fun t _ => (continuous_apply t).mul_const _
      · simp only [Fin.insertNth_apply_succAbove]
        exact continuous_apply _
    · intro x hx
      rw [linear_formula f hf, Fin.sum_univ_succAbove _ i] at hx
      change (x i : ℚ_[p]) * a i + ∑ t, (x (i.succAbove t) : ℚ_[p]) * a (i.succAbove t) = 0 at hx
      refine ⟨fun t => x (i.succAbove t), ?_⟩
      funext l
      change i.insertNth (α := fun _ => ℤ_[p]) (∑ t, x (i.succAbove t) * b t)
        (fun t => x (i.succAbove t)) l = x l
      induction l using Fin.succAboveCases i
      · rw [Fin.insertNth_apply_same]
        apply PadicInt.ext
        apply mul_right_cancel₀ (norm_pos_iff.mp hi0)
        rw [coe_sum, Finset.sum_mul, ← neg_eq_of_add_eq_zero_left hx, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [coe_mul, mul_assoc, hb, mul_neg]
      · rw [Fin.insertNth_apply_succAbove]

/-- A nonzero additive character on the principal units cuts the number of
necessary generators by one, with no restriction on its image in the field. -/
theorem add_kernel_generated (hp : 2 < p)
    (χ : (Fin k → U p) →* Multiplicative ℚ_[p]) (hχ : Continuous χ) (hne : χ ≠ 1) :
    ∃ g : Fin (k - 1) → Fin k → ℤ_[p], Principal g ∧
      ∀ z, χ z = 1 → (fun j => (z j).val.val) ∈ generated g := by
  let f : (Fin k → ℤ_[p]) →+ ℚ_[p] :=
    AddMonoidHom.mk' (fun x => (χ (vectorExp hp x)).toAdd) fun x y => by
      rw [vectorExp_add, map_mul, toAdd_mul]
  have hf : Continuous f := continuous_toAdd.comp (hχ.comp (vectorExp_continuous hp))
  have hf0 : f ≠ 0 := by
    intro he
    apply hne
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := vectorExp_surj hp z
    apply toAdd.injective
    exact DFunLike.congr_fun he x
  obtain ⟨G, hG, hker⟩ := parametrize_kernel f hf hf0
  obtain ⟨g, hg, hall⟩ := image_generated (fun y => vectorExp hp (G y))
    ((vectorExp_continuous hp).comp hG) (fun x y => by rw [map_add, vectorExp_add])
  refine ⟨g, hg, fun z hz => ?_⟩
  obtain ⟨x, rfl⟩ := vectorExp_surj hp z
  obtain ⟨y, rfl⟩ := hker x (congrArg toAdd hz)
  exact hall y

/-- The same bound for a nontrivial multiplicative principal-unit character. -/
theorem kernel_generated (hp : 2 < p) (χ : (Fin k → U p) →* U p)
    (hχ : Continuous χ) (hne : χ ≠ 1) :
    ∃ g : Fin (k - 1) → Fin k → ℤ_[p], Principal g ∧
      ∀ z, χ z = 1 → (fun j => (z j).val.val) ∈ generated g := by
  let j : U p →* Multiplicative ℚ_[p] :=
    (AddMonoidHom.toMultiplicative (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom).comp
      (principalEquiv hp).symm.toMulEquiv.toMonoidHom
  have hj : Continuous j := continuous_ofAdd.comp (isOpenEmbedding_coe.continuous.comp
    (continuous_toAdd.comp (principalEquiv hp).continuous_invFun))
  have hji : Function.Injective j := by
    intro u v huv
    apply (principalEquiv hp).symm.injective
    apply toAdd.injective
    exact PadicInt.ext (congrArg toAdd huv)
  have hne' : j.comp χ ≠ 1 := by
    intro he
    apply hne
    apply MonoidHom.ext
    intro z
    apply hji
    rw [MonoidHom.one_apply, map_one]
    exact DFunLike.congr_fun he z
  obtain ⟨g, hg, hall⟩ := add_kernel_generated hp (j.comp χ) (hj.comp hχ) hne'
  exact ⟨g, hg, fun z hz => hall z (by rw [MonoidHom.comp_apply, hz, map_one])⟩

#print axioms graph_generated
#print axioms add_kernel_generated
#print axioms kernel_generated
end TorsionFields.Geometry.RankTest
