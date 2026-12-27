import Research.Geometry.SemisimpleFamilyDescent

/-! Characters and two-dimensional subquotients of commuting matrix actions. -/
noncomputable section
namespace TorsionFields.Geometry.SemisimpleFamily
open Module Module.End
open scoped Classical Matrix

section Characters
variable {A E V : Type*} [Monoid A] [Field E] [AddCommGroup V] [Module E V]

/-- An eigenvalue of a family of invertible operators is a unit-valued character. -/
theorem eigencharacter (f : A →* End E V) (hu : ∀ i, IsUnit (f i))
    {v : V} (hv : v ≠ 0) {c : A → E} (he : ∀ i, f i v = c i • v) :
    ∃ χ : A →* Eˣ, ∀ i, (χ i : E) = c i := by
  have hn (i) : c i ≠ 0 := by
    intro h
    apply hv
    apply ((isUnit_iff _).mp (hu i)).injective
    rw [he, h, zero_smul, map_zero]
  let χ : A →* Eˣ := {
    toFun i := Units.mk0 _ (hn i)
    map_one' := by
      apply Units.ext
      change c 1 = 1
      apply smul_left_injective E hv
      change c 1 • v = (1 : E) • v
      rw [← he, map_one, one_apply, one_smul]
    map_mul' i j := by
      apply Units.ext
      change c (i * j) = c i * c j
      apply smul_left_injective E hv
      change c (i * j) • v = (c i * c j) • v
      rw [← he, map_mul, mul_apply, he, map_smul, he, smul_smul, mul_comm] }
  exact ⟨χ, fun _ => rfl⟩

/-- The linear numerator of a first off-diagonal entry obeys the Leibniz rule.
After division by the eigencharacter it is an additive character. -/
theorem offDiagonal_character (f : A →* End E V) (χ : A →* Eˣ) (w : V)
    (he : ∀ i j, f i (f j w - (χ j : E) • w) = (χ i : E) • (f j w - (χ j : E) • w))
    (ℓ : V →ₗ[E] E) (hw : ℓ w = 0) :
    ∃ a : A →* Multiplicative E, ∀ i, (a i).toAdd = ℓ (f i w) / (χ i : E) := by
  have hr (i j) : ℓ (f (i * j) w) = ℓ (f i w) * (χ j : E) + (χ i : E) * ℓ (f j w) := by
    have h := congrArg ℓ (he i j)
    simp only [map_sub, map_smul, hw, mul_zero, sub_zero, smul_eq_mul] at h
    rw [map_mul, mul_apply, sub_eq_iff_eq_add'.mp h, mul_comm (χ j : E)]
  let a : A →* Multiplicative E := {
    toFun i := Multiplicative.ofAdd (ℓ (f i w) / (χ i : E))
    map_one' := by rw [map_one, one_apply, hw, zero_div, ofAdd_zero]
    map_mul' i j := by
      rw [← ofAdd_add, div_add_div _ _ (χ i).ne_zero (χ j).ne_zero, hr, map_mul, Units.val_mul] }
  exact ⟨a, fun _ => rfl⟩

/-- A semisimple operator has no nontrivial second layer. -/
lemma eq_smul_of_second_kernel {f : End E V} (hf : f.IsSemisimple) {w : V} {c : E}
    (h : f (f w - c • w) = c • (f w - c • w)) : f w = c • w := by
  apply mem_eigenspace_iff.mp
  rw [← hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, mem_maxGenEigenspace]
  exact ⟨2, by rw [sq]; exact sub_eq_zero.mpr h⟩

end Characters

section Matrices
variable {A D n : Type*} [CommMonoid A] [Field D] [PerfectField D] [Fintype n] [DecidableEq n]
  (M : A →* Matrix n n D) (hu : ∀ i, IsUnit (M i))

include hu in
/-- A simultaneous eigenbasis with all its unit-valued multiplicative characters. -/
theorem finite_eigencharacters (hs : ∀ i, IsSemisimple (Matrix.toLin' (M i))) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧
      ∃ (B : Basis n E (n → E)) (χ : n → A →* Eˣ),
        ∀ j i, extend E (M i) (B j) = (χ j i : E) • B j := by
  obtain ⟨E, hE, B, hB⟩ := finite_eigenbasis M (fun i j => (Commute.all i j).map M) hs
  have h (j) : ∃ χ : A →* Eˣ, ∀ i, extend E (M i) (B j) = (χ i : E) • B j := by
    obtain ⟨c, hc⟩ := hB j
    obtain ⟨χ, hχ⟩ := eigencharacter ((extend E).toMonoidHom.comp M)
      (fun i => (hu i).map (extend E)) (B.ne_zero j) hc
    exact ⟨χ, fun i => by rw [hχ, hc]⟩
  choose χ hχ using h
  exact ⟨E, hE, B, χ, hχ⟩

include hu in
/-- A nonsimple family of invertible matrices yields a nonzero additive
character over a single finite extension. Its numerator and denominator are
fixed matrix coefficients, and the denominator is a unit character. -/
theorem finite_additive_character (hs : ∃ i, ¬ IsSemisimple (Matrix.toLin' (M i))) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧
      ∃ (χ : A →* Eˣ) (a : A →* Multiplicative E) (v w : n → E) (k : n),
        v k = 1 ∧ w k = 0 ∧ (∀ i, extend E (M i) v = (χ i : E) • v) ∧
        (∀ i j, extend E (M i) (extend E (M j) w - (χ j : E) • w) =
          (χ i : E) • (extend E (M j) w - (χ j : E) • w)) ∧
        (∀ i, (χ i : E) = extend E (M i) v k) ∧
        (∀ i, (a i).toAdd = extend E (M i) w k / (χ i : E)) ∧
        ∃ i, (a i).toAdd ≠ 0 := by
  obtain ⟨E, hE, c, v, w, k, hv, hw, he, hr, i₀, hi₀⟩ :=
    finite_second_kernel M (fun i j => (Commute.all i j).map M) hs
  let f := (extend E).toMonoidHom.comp M
  have hv0 : v ≠ 0 := fun h => one_ne_zero (hv.symm.trans (congrFun h k))
  obtain ⟨χ, hχ⟩ := eigencharacter f (fun i => (hu i).map (extend E)) hv0 he
  simp_rw [← hχ] at he hr
  obtain ⟨a, ha⟩ := offDiagonal_character f χ w hr (LinearMap.proj k) hw
  refine ⟨E, hE, χ, a, v, w, k, hv, hw, he, hr, fun i => ?_, ha, i₀, ?_⟩
  · rw [he, Pi.smul_apply, hv, smul_eq_mul, mul_one]
  · rw [ha]
    exact div_ne_zero hi₀ (χ i₀).ne_zero

include hu in
/-- The powers may vary with the particular return operator. -/
theorem isSemisimple_of_powers [CharZero D]
    (hs : ∀ i, ∃ m : ℕ, 0 < m ∧ IsSemisimple (Matrix.toLin' (M (i ^ m)))) :
    ∀ i, IsSemisimple (Matrix.toLin' (M i)) := by
  by_contra! h
  obtain ⟨E, -, χ, a, -, w, k, -, hw, -, hr, -, ha, i, hi⟩ := finite_additive_character M hu h
  obtain ⟨m, hm, hmi⟩ := hs i
  have hpow := eq_smul_of_second_kernel ((isSemisimple_extend_iff E _).mpr hmi)
    (hr (i ^ m) (i ^ m))
  have he : (a (i ^ m)).toAdd = 0 := by
    rw [ha, hpow, Pi.smul_apply, hw, smul_zero, zero_div]
  rw [map_pow, toAdd_pow, nsmul_eq_mul] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi he

end Matrices

/-- A two-dimensional subquotient rather than a subspace is needed in general:
we quotient out the common eigenvectors invisible to the chosen coordinate.
The last clause asserts linear independence of the two remaining classes. -/
theorem second_kernel_subquotient {ι E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : ι → End E V) (χ : ι → Eˣ) (a : ι → Multiplicative E) (v w : V) (ℓ : V →ₗ[E] E)
    (hv : ℓ v = 1) (hw : ℓ w = 0) (he : ∀ i, f i v = (χ i : E) • v)
    (hr : ∀ i j, f i (f j w - (χ j : E) • w) = (χ i : E) • (f j w - (χ j : E) • w))
    (ha : ∀ i, (a i).toAdd = ℓ (f i w) / (χ i : E)) (hn : ∃ i, (a i).toAdd ≠ 0) :
    ∃ P : Submodule E V, (∀ i, Set.MapsTo (f i) P P) ∧
      (∀ i, P.mkQ (f i v) = (χ i : E) • P.mkQ v) ∧
      (∀ i, P.mkQ (f i w) = (χ i : E) • (P.mkQ w + (a i).toAdd • P.mkQ v)) ∧
      ∀ r s : E, r • P.mkQ v + s • P.mkQ w = 0 → r = 0 ∧ s = 0 := by
  let Q := ⨅ i, (f i).eigenspace (χ i : E)
  let P := Q ⊓ LinearMap.ker ℓ
  have hQ (x : V) : x ∈ Q ↔ ∀ i, f i x = (χ i : E) • x := by
    simp only [Q, Submodule.mem_iInf, mem_eigenspace_iff]
  refine ⟨P, ?_, fun i => by rw [he, map_smul], ?_, ?_⟩
  · intro i x hx
    rw [(hQ _).mp hx.1 i]
    exact P.smul_mem _ hx
  · intro i
    rw [← map_smul, ← map_add, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, smul_add, smul_smul, ha, mul_div_cancel₀ _ (χ i).ne_zero,
      ← sub_sub]
    refine ⟨Q.sub_mem ((hQ _).mpr fun j => hr j i) (Q.smul_mem _ ((hQ _).mpr he)), ?_⟩
    simp [LinearMap.mem_ker, hw, hv]
  · intro r s h
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have hr0 : r = 0 := by simpa [hv, hw] using (LinearMap.mem_ker.mp h.2)
    refine ⟨hr0, ?_⟩
    obtain ⟨i, hi⟩ := hn
    have h' := congrArg ℓ ((hQ _).mp h.1 i)
    simp only [hr0, zero_smul, zero_add, map_smul, hw, mul_zero, smul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_right (fun h0 => hi (by rw [ha, h0, zero_div]))

section Endomorphisms
variable {D V : Type*} [Field D] [AddCommGroup V] [Module D V]

/-- Convert an abstract family to matrices in any one basis. -/
theorem isSemisimple_toMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (b : Basis n D V) (f : End D V) :
    IsSemisimple (Matrix.toLin' (LinearMap.toMatrixAlgEquiv b f)) ↔ f.IsSemisimple := by
  symm
  exact LinearEquiv.isSemisimple_iff _ _ b.equivFun
    (LinearMap.ext fun x => (LinearMap.toMatrix_mulVec_repr b b f x).symm)

/-- In characteristic zero an invertible operator with a semisimple positive
power is itself semisimple. -/
theorem isSemisimple_of_pow [CharZero D] [FiniteDimensional D V]
    {f : End D V} (hu : IsUnit f) {m : ℕ} (hm : 0 < m) (hs : (f ^ m).IsSemisimple) :
    f.IsSemisimple := by
  let b := Module.finBasis D V
  let M := powersHom _ (LinearMap.toMatrixAlgEquiv b f)
  have hunit (i) : IsUnit (M i) := (hu.map (LinearMap.toMatrixAlgEquiv b)).pow i.toAdd
  have hpow (i) : ∃ k : ℕ, 0 < k ∧ IsSemisimple (Matrix.toLin' (M (i ^ k))) := by
    refine ⟨m, hm, ?_⟩
    simp only [M, powersHom_apply, toAdd_pow, smul_eq_mul, pow_mul, ← map_pow]
    exact (isSemisimple_toMatrix_iff b _).mpr (hs.pow _)
  have h := isSemisimple_of_powers M hunit hpow (Multiplicative.ofAdd 1)
  rw [show M (Multiplicative.ofAdd 1) = LinearMap.toMatrixAlgEquiv b f from pow_one _] at h
  exact (isSemisimple_toMatrix_iff b f).mp h

end Endomorphisms

#print axioms isSemisimple_of_pow
#print axioms finite_eigencharacters
#print axioms finite_additive_character
#print axioms isSemisimple_of_powers
#print axioms second_kernel_subquotient
end TorsionFields.Geometry.SemisimpleFamily
