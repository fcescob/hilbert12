import Research.Geometry.CMSeparation
import Research.Geometry.CMArithmeticBox
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny

/-! Rationality of the geometric centralizer from cyclic prime-to-characteristic division. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New New.Variety NumberField
open scoped MonoidalCategory

variable {k : Type} [Field k] {A B : Over (Spec (.of k))} [IsAbelianScheme A] [IsAbelianScheme B]
  {ι : Type} [Finite ι] {E : Type} [Field E] [NumberField E]

section Detection
variable {I : Type*} [Fintype I] {L : LineBundle B.left ι}

lemma isAdditive_sum_zsmul (f : I → (A ⟶ B)) (hf : ∀ i, IsAdditive (f i)) (w : I → ℤ) :
    IsAdditive (∑ i, w i • f i) := by
  have eval {T : Over (Spec (.of k))} (x : T ⟶ A) :
      x ≫ (∑ i, w i • f i) = ∑ i, w i • x ≫ f i := by
    let e : (A ⟶ B) →+ (T ⟶ B) := AddMonoidHom.mk' (x ≫ ·) (comp_add x)
    exact (map_sum e _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_zsmul e _ _)
  apply isAdditive_of_universal
  rw [eval, eval, eval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hf i
  rw [add_comp, smul_add]

/-- For a fixed finite family of homomorphisms, division at a level at least linear in
its coefficients detects every nonzero combination. The constant precedes both the
level and the coefficients. -/
theorem exists_sum_detection_bound [IsAlgClosed k] (emb : L.IsProjEmbedding B.hom)
    (hl : L.picClass.ParallelogramLaw) (f : I → (A ⟶ B)) (hf : ∀ i, IsAdditive (f i)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n H : ℕ}, (n : k) ≠ 0 → C * H ≤ n → ∀ w : I → ℤ,
      (∀ i, (w i).natAbs ≤ H) →
      (∀ x : 𝟙_ _ ⟶ A, n • x = 0 → x ≫ (∑ i, w i • f i) = 0) → ∑ i, w i • f i = 0 := by
  let M := ∑ i, L.picClass.pull (f i).left
  have hm : M.ParallelogramLaw := parallelogramLaw_sum_pull hl f hf
  have he : Effective (A := A) M := Effective.sum Finset.univ _ fun i _ ↦
    Effective.pull_projEmbedding emb (f i)
  obtain ⟨t, ht, sep⟩ := exists_separation emb hl hm
  let C := t * 2 ^ Fintype.card I
  refine ⟨C, by unfold C; positivity, fun {n H} hn hsize w hw kill ↦ ?_⟩
  apply sep n hn _ (isAdditive_sum_zsmul f hf w) kill
  have h := (Bounded.pull_finset_sum_zsmul emb.isLinearSystem hl Finset.univ f w
    (fun i _ ↦ hw i)).nsmul t
  rw [Finset.card_univ, smul_smul, ← mul_assoc] at h
  refine h.trans (he.bounded_nsmul ?_)
  calc
    C * H ^ 2 ≤ C ^ 2 * H ^ 2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) C)
    _ = (C * H) ^ 2 := (mul_pow ..).symm
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hsize 2

end Detection

/-- On a generator on which `g` acts by `b`, the evaluation of a combination is
represented by this residue in the order modulo `n`. Using the whole quotient as
target also handles a cyclic module with a larger annihilator. -/
private theorem exists_box_congruence {I : Type} [Fintype I] (basis : Module.Basis I ℤ (𝓞 E))
    (b : 𝓞 E) {C H : ℕ} (hC : 0 < C) (hH : C ^ Module.finrank ℚ E ≤ H) :
    ∃ w : Option I → ℤ, w ≠ 0 ∧
      (↑(C * H + 1) : 𝓞 E) ∣ w none • b + basis.equivFun.symm (fun i ↦ w (some i)) ∧
      ∀ i, (w i).natAbs ≤ H := by
  let n := C * H + 1
  let J := Ideal.span {(n : 𝓞 E)}
  have : Finite (𝓞 E ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have size : Nat.card (𝓞 E ⧸ J) = n ^ Module.finrank ℚ E := by
    rw [← RingOfIntegers.rank]
    exact Ideal.absNorm_span_natCast (S := 𝓞 E) n
  have hI : Fintype.card (Option I) = Module.finrank ℚ E + 1 := by
    rw [Fintype.card_option, ← RingOfIntegers.rank, Module.finrank_eq_card_basis basis]
  let value : (Option I → ℤ) →+ 𝓞 E := AddMonoidHom.mk'
    (fun w ↦ w none • b + basis.equivFun.symm (fun i ↦ w (some i))) (by
      intro u v
      change (u none + v none) • b +
        basis.equivFun.symm ((fun i ↦ u (some i)) + (fun i ↦ v (some i))) = _
      rw [add_smul, map_add, add_add_add_comm])
  obtain ⟨w, hw, hz, bound⟩ := exists_box_relation hI hC hH size.le
    ((Ideal.Quotient.mk J).toAddMonoidHom.comp value)
  exact ⟨w, hw, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz), bound⟩

variable [ModuleObj (𝓞 E) A]

/-- A nonzero additive endomorphism already rules out the zero abelian scheme.
Thus no nonzero order scalar, being an isogeny, can be the zero map. -/
theorem orderScalar_injective_of_nonzero {g : A ⟶ A} [IsAdditive g] (hg : g ≠ 0) :
    Function.Injective (fun a : 𝓞 E ↦ a • 𝟙 A) := by
  intro a b hab
  by_contra hne
  have hz : (a - b) • 𝟙 A = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
  have := isIsogeny_globalOrderScalar A (a - b) (sub_ne_zero.mpr hne)
  have : Epi ((a - b) • 𝟙 A).left := Flat.epi_of_flat_of_surjective _
  have : Epi ((a - b) • 𝟙 A) := Over.epi_of_epi_left _
  apply hg
  apply (cancel_epi ((a - b) • 𝟙 A)).mp
  rw [hz, AddMonObj.zero_comp, comp_zero]

variable [IsAlgClosed k] {p : ℕ} [CharP k p] {L : LineBundle A.left ι}

/-- The order-linear geometric endomorphisms are rational order scalars. Cyclicity
alone suffices: the cardinality bound comes from the order quotient, and faithfulness
for nonzero `g` follows from scalar isogenies. -/
theorem exists_centralizer_relation_of_cyclic (emb : L.IsProjEmbedding A.hom)
    (hl : L.picClass.ParallelogramLaw) (hp : p.Prime)
    (cyclic : ∀ n : ℕ, 0 < n → n.Coprime p → ∃ x : 𝟙_ _ ⟶ A, n • x = 0 ∧
      ∀ y : 𝟙_ _ ⟶ A, n • y = 0 → ∃ a : 𝓞 E, a • x = y)
    (g : A ⟶ A) [IsLinear (R := 𝓞 E) g] :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ a : 𝓞 E, m • g = a • 𝟙 A := by
  by_cases hg : g = 0
  · exact ⟨1, one_ne_zero, 0, by rw [one_smul, hg, zero_smul]⟩
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let basis : Module.Basis I ℤ (𝓞 E) := RingOfIntegers.basis E
  let f : Option I → (A ⟶ A) := fun
    | none => g
    | some i => basis i • 𝟙 A
  have hf : ∀ i, IsAdditive (f i) := by
    rintro (_ | i)
    · exact inferInstanceAs (IsAdditive g)
    · exact inferInstanceAs (IsAdditive (basis i • 𝟙 A))
  obtain ⟨c, hc, detect⟩ := exists_sum_detection_bound emb hl f hf
  let C := p * c
  let H := C ^ Module.finrank ℚ E
  let n := C * H + 1
  have hC : 0 < C := Nat.mul_pos hp.pos hc
  have hn : n.Coprime p := box_modulus_coprime (dvd_mul_right p c) H
  have hsize : c * H ≤ n := (Nat.mul_le_mul_right H (Nat.le_mul_of_pos_left c hp.pos)).trans
    (Nat.le_succ _)
  obtain ⟨x, hx, gen⟩ := cyclic n (Nat.succ_pos _) hn
  obtain ⟨b, hb⟩ := gen (x ≫ g) (by rw [← nsmul_comp, hx, AddMonObj.zero_comp])
  have scalar (y : 𝟙_ _ ⟶ A) (hy : n • y = 0) : y ≫ g = b • y := by
    obtain ⟨a, rfl⟩ := gen y hy
    rw [IsLinear.smul_comp, ← hb, smul_comm]
  obtain ⟨w, hw, div, bound⟩ := exists_box_congruence basis b hC (le_refl H)
  let a := basis.equivFun.symm (fun i ↦ w (some i))
  have expand : ∑ i, w i • f i = w none • g + a • 𝟙 A := by
    rw [Fintype.sum_option]
    simp only [f, a, Module.Basis.equivFun_symm_apply, Finset.sum_smul, smul_assoc]
  have kill (y : 𝟙_ _ ⟶ A) (hy : n • y = 0) : y ≫ (∑ i, w i • f i) = 0 := by
    rw [expand, comp_add, AddGrpObj.comp_zsmul, scalar y hy, ModuleObj.comp_smul,
      Category.comp_id, ← smul_assoc, ← add_smul]
    obtain ⟨d, hd⟩ := div
    change w none • b + a = (n : 𝓞 E) * d at hd
    rw [hd, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hy, smul_zero]
  have eqn := detect (coprime_cast_ne_zero k hp hn) hsize w bound kill
  rw [expand] at eqn
  refine ⟨w none, fun hz ↦ hw ?_, -a, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left eqn⟩
  rw [hz, zero_smul, zero_add] at eqn
  have ha : a = 0 := orderScalar_injective_of_nonzero hg (eqn.trans (zero_smul _ _).symm)
  have hs : (fun i ↦ w (some i)) = 0 := basis.equivFun.symm.injective
    (ha.trans (map_zero _).symm)
  funext i
  cases i with
  | none => exact hz
  | some i => exact congrFun hs i

/-- Form with a rank-one marking at every prime-to-characteristic level. -/
theorem exists_centralizer_relation (emb : L.IsProjEmbedding A.hom)
    (hl : L.picClass.ParallelogramLaw) (hp : p.Prime)
    (free : ∀ n : ℕ, 0 < n → n.Coprime p → Nonempty ((𝓞 E ⧸ Ideal.span {(n : 𝓞 E)}) ≃ₗ[𝓞 E]
      Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E)))
    (g : A ⟶ A) [IsLinear (R := 𝓞 E) g] :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ a : 𝓞 E, m • g = a • 𝟙 A := by
  refine exists_centralizer_relation_of_cyclic emb hl hp (fun n hn hnp ↦ ?_) g
  obtain ⟨e⟩ := free n hn hnp
  refine ⟨(e 1).val, ?_, fun y hy ↦ ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact (e 1).property
  · let z : Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E) :=
      ⟨y, by rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, hy]⟩
    obtain ⟨q, hq⟩ := e.surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h : a • e 1 = z := by rw [← map_smul, Algebra.smul_def, mul_one]; exact hq
    exact ⟨a, congrArg Subtype.val h⟩

end TorsionFields.Geometry.CMModel
