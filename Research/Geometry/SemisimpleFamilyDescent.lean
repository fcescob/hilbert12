import Research.Geometry.SemisimpleFamily

/-! Descend simultaneous eigenbases and second-kernel witnesses through finite
extensions. Only finitely many vector entries need to be adjoined, even when
the family of operators is infinite. -/
noncomputable section
namespace TorsionFields.Geometry.SemisimpleFamily
open Module Module.End
open scoped Classical Matrix

variable {ι n D : Type*} [Field D] [Fintype n] [DecidableEq n]

lemma map_extend {E L : Type*} [Field E] [Field L] [Algebra D E] [Algebra D L]
    (σ : E →ₐ[D] L) (M : Matrix n n D) (v : n → E) (i : n) :
    σ (extend E M v i) = extend L M (σ ∘ v) i := by
  have hm : (M.map (algebraMap D E)).map σ.toRingHom = M.map (algebraMap D L) :=
    Matrix.ext fun _ _ => σ.commutes _
  exact (σ.toRingHom.map_mulVec (M.map (algebraMap D E)) v i).trans (by rw [hm]; rfl)

/-- The basis obtained by applying a field embedding to all entries. -/
def mapBasis {E : Type*} (L : Type*) [Field E] [Field L] [Algebra E L] (B : Basis n E (n → E)) :
    Basis n L (n → L) := by
  let P := (Pi.basisFun E n).toMatrix B
  have hu : IsUnit P := ⟨⟨P, B.toMatrix (Pi.basisFun E n),
    (Pi.basisFun E n).toMatrix_mul_toMatrix_flip B,
    B.toMatrix_mul_toMatrix_flip (Pi.basisFun E n)⟩, rfl⟩
  let A := (algebraMap E L).mapMatrix P
  have ha : IsUnit A := hu.map _
  exact (Pi.basisFun L n).map ((isUnit_iff _).mp (ha.map Matrix.toLinAlgEquiv') |>
    LinearEquiv.ofBijective (Matrix.toLinAlgEquiv' A))

lemma mapBasis_apply {E : Type*} (L : Type*) [Field E] [Field L] [Algebra E L]
    (B : Basis n E (n → E)) (j : n) :
    mapBasis L B j = algebraMap E L ∘ B j := by
  simp only [mapBasis, Basis.map_apply, LinearEquiv.ofBijective_apply, Pi.basisFun_apply,
    Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
  funext k
  simp only [Matrix.col_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply,
    Pi.basisFun_repr, Function.comp_apply]

/-- The same frame and eigenvalues can be used after further extension. -/
lemma mapBasis_eigen {E : Type*} (L : Type*) [Field E] [Field L] [Algebra D E]
    [Algebra D L] [Algebra E L] [IsScalarTower D E L]
    {B : Basis n E (n → E)} {j : n} {M : Matrix n n D} {c : E}
    (h : extend E M (B j) = c • B j) :
    extend L M (mapBasis L B j) = algebraMap E L c • mapBasis L B j := by
  rw [mapBasis_apply]
  funext k
  refine (map_extend (IsScalarTower.toAlgHom D E L) M (B j) k).symm.trans ?_
  rw [h, Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

omit [DecidableEq n] in
private lemma descend {J : Type*} [Finite J] (x : J → n → AlgebraicClosure D) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧
      ∃ v : J → n → E, ∀ j, E.val ∘ v j = x j := by
  let t (a : J × n) := x a.1 a.2
  let E := IntermediateField.adjoin D (Set.range t)
  have : Finite (Set.range t) := Set.finite_range t
  refine ⟨E, IntermediateField.finiteDimensional_adjoin (fun y _ =>
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral), ?_⟩
  let v (j : J) (i : n) : E :=
    ⟨x j i, IntermediateField.subset_adjoin D _ ⟨(j, i), rfl⟩⟩
  exact ⟨v, fun _ => rfl⟩

variable (M : ι → Matrix n n D)

private lemma descend_eigen {E : IntermediateField D (AlgebraicClosure D)}
    {x : n → AlgebraicClosure D} (hx : x ≠ 0) {v : n → E} (hv : E.val ∘ v = x)
    {χ : ι → AlgebraicClosure D} (he : ∀ i, extend (AlgebraicClosure D) (M i) x = χ i • x) :
    ∃ c : ι → E, (∀ i, extend E (M i) v = c i • v) ∧ ∀ i, E.val (c i) = χ i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  change x k ≠ 0 at hk
  let c (i : ι) := extend E (M i) v k / v k
  have hc (i) : E.val (c i) = χ i := by
    have hvk : E.val (v k) = x k := congrFun hv k
    rw [show c i = _ from rfl, map_div₀, map_extend, hv, he, hvk, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ hk]
  refine ⟨c, fun i => funext fun l => E.val.injective ?_, hc⟩
  have hvl : E.val (v l) = x l := congrFun hv l
  change E.val (extend E (M i) v l) = E.val ((c i • v) l)
  rw [map_extend, hv, he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hc, hvl]

variable [PerfectField D] (hc : ∀ i j, Commute (M i) (M j))

include hc in
/-- Simultaneous diagonalization of a commuting semisimple family over one
finite extension. Neither invertibility nor finiteness of `ι` is required. -/
theorem finite_eigenbasis (hs : ∀ i, IsSemisimple (Matrix.toLin' (M i))) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧
      ∃ B : Basis n E (n → E), ∀ j, ∃ χ : ι → E, ∀ i, extend E (M i) (B j) = χ i • B j := by
  let L := AlgebraicClosure D
  obtain ⟨B, hB⟩ := eigenbasis_of_isAlgClosed (fun i => extend L (M i))
    (fun i j => (hc i j).map _) (Pi.basisFun L n)
    (fun i => (isSemisimple_extend_iff L _).mpr (hs i))
  obtain ⟨E, hE, v, hv⟩ := descend B
  have hli : LinearIndependent E v := by
    apply LinearIndependent.of_comp ((Algebra.linearMap E L).compLeft n)
    have he : (Algebra.linearMap E L).compLeft n ∘ v = B := funext hv
    rw [he]
    refine LinearIndependent.restrict_scalars ?_ B.linearIndependent
    simpa only [Algebra.smul_def, mul_one] using (algebraMap E L).injective
  have htop := hli.span_eq_top_of_card_eq_finrank' (finrank_pi E).symm
  refine ⟨E, hE, Basis.mk hli htop.ge, fun j => ?_⟩
  obtain ⟨χ, hχ⟩ := hB j
  obtain ⟨c, h, -⟩ := descend_eigen M (B.ne_zero j) (hv j) hχ
  simp only [Basis.mk_apply]
  exact ⟨c, h⟩

omit [PerfectField D] [Fintype n] [DecidableEq n] in
private lemma normalize_layer {K : Type*} [Field K] (f : ι → End K (n → K)) (χ : ι → K)
    (u : n → K) (hn : ∃ j, f j u - χ j • u ≠ 0)
    (he : ∀ i j, f i (f j u - χ j • u) = χ i • (f j u - χ j • u)) :
    ∃ (v w : n → K) (k : n), v k = 1 ∧ w k = 0 ∧
      (∀ i, f i v = χ i • v) ∧ (∀ i j, f i (f j w - χ j • w) = χ i • (f j w - χ j • w)) ∧
      ∃ j, f j w k ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  let y := f j u - χ j • u
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hj
  change y k ≠ 0 at hk
  let v := (y k)⁻¹ • y
  let w := u - u k • v
  have hv : v k = 1 := inv_mul_cancel₀ hk
  have hw : w k = 0 := by simp [w, hv]
  have hev (i) : f i v = χ i • v := by
    rw [show v = _ from rfl, map_smul, show f i y = χ i • y from he i j, smul_comm]
  have hdiff (i) : f i w - χ i • w = f i u - χ i • u := by
    simp only [w, map_sub, map_smul, hev, smul_sub, smul_comm (u k) (χ i), sub_sub_sub_cancel_right]
  refine ⟨v, w, k, hv, hw, hev, fun i l => by rw [hdiff, he], j, ?_⟩
  have hy : f j w k = y k := by simpa [hw, y] using congrFun (hdiff j) k
  exact hy ▸ hk

include hc in
/-- The first nonscalar layer descends, with normalized representatives: the
`k`-th coordinate pairs to one with `v`, to zero with `w`, and detects a
nonzero off-diagonal entry. -/
theorem finite_second_kernel (hs : ∃ i, ¬ IsSemisimple (Matrix.toLin' (M i))) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧
      ∃ (χ : ι → E) (v w : n → E) (k : n), v k = 1 ∧ w k = 0 ∧
        (∀ i, extend E (M i) v = χ i • v) ∧
        (∀ i j, extend E (M i) (extend E (M j) w - χ j • w) =
          χ i • (extend E (M j) w - χ j • w)) ∧ ∃ j, extend E (M j) w k ≠ 0 := by
  let L := AlgebraicClosure D
  let f (i) := extend L (M i)
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨χ, u, hn, he⟩ := second_kernel_of_isAlgClosed f (fun i j => (hc i j).map _)
    ⟨i₀, fun h => hi₀ ((isSemisimple_extend_iff L _).mp h)⟩
  obtain ⟨x, y, k, hx, hy, hx', hy', j₀, hj₀⟩ := normalize_layer f χ u hn he
  obtain ⟨E, hE, z, hz⟩ := descend (fun b : Bool => if b then x else y)
  let v := z true
  let w := z false
  have hv : E.val ∘ v = x := hz true
  have hw : E.val ∘ w = y := hz false
  have hx0 : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h k))
  obtain ⟨c, hc', hcval⟩ := descend_eigen M hx0 hv hx'
  refine ⟨E, hE, c, v, w, k, E.val.injective ?_, E.val.injective ?_, hc', ?_, j₀, ?_⟩
  · exact (congrFun hv k).trans (hx.trans (map_one E.val).symm)
  · exact (congrFun hw k).trans (hy.trans (map_zero E.val).symm)
  · intro i j
    let r := extend E (M j) w - c j • w
    have hr : E.val ∘ r = f j y - χ j • y := by
      funext l
      have hl : E.val (w l) = y l := congrFun hw l
      simp only [Function.comp_apply, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
        map_mul, map_extend, hw, hcval, hl, f, L]
    change extend E (M i) r = c i • r
    funext l
    apply E.val.injective
    have hl : E.val (r l) = (f j y - χ j • y) l := congrFun hr l
    change E.val (extend E (M i) r l) = E.val ((c i • r) l)
    rw [map_extend, hr, Pi.smul_apply, smul_eq_mul, map_mul, hcval, hl]
    exact congrFun (hy' i j) l
  · intro h
    apply hj₀
    have H := congrArg E.val h
    rw [map_extend, hw, map_zero] at H
    exact H

#print axioms finite_eigenbasis
#print axioms finite_second_kernel
end TorsionFields.Geometry.SemisimpleFamily
