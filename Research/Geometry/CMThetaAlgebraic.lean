import Lib.Shimura.ArcExtension
import Lib.Shimura.Uniformisation.AppellHumbert
import Research.Geometry.CMThetaTranslation

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/AlgebraicThetaPowers.lean.
   Use the local translation descent theorem and retain only the period-map construction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.ThetaTori New.Variety
open New.PointFn
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
  (u : Uniformisation A V)

local notation "e" => atGeneric (O := ℂ) u.expMap

/-- A family of sections generates on all field-valued points as soon as it
generates on the marked exponential. Its common zero set on each chart is closed. -/
private theorem generates_of_exp {I J : Type} {M : LineBundle A.left I}
    (s : J → M.H0 ℂ) (gen : ∀ i z, LandsIn (e z) (M.opens i) →
      ∃ j, (s j).val i (.of ℂ) (e z) ≠ 0)
    (i : I) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left)
    (ht : LandsIn t (M.opens i)) : ∃ j, (s j).val i (.of K) t ≠ 0 := by
  classical
  choose r hr using fun j ↦ ((s j).property.1.1 i).exists_ofSection
  let U := ⨆ j, A.left.basicOpen (r j)
  have inside (k : Type) [Field k] {p : Spec (CommRingCat.of k) ⟶ A.left}
      (hp : LandsIn p (M.opens i)) (j : J) :
      p (IsLocalRing.closedPoint k) ∈ A.left.basicOpen (r j) ↔ (s j).val i _ p ≠ 0 := by
    rw [← landsIn_iff_mem, landsIn_basicOpen hp, hr j _ p hp, isUnit_iff_ne_zero]
  by_contra! bad
  let S : Set A.left := (M.opens i : Set A.left) ∩ (U : Set A.left)ᶜ
  have ne : S.Nonempty := by
    refine ⟨t (IsLocalRing.closedPoint K), landsIn_iff_mem.mp ht, ?_⟩
    intro h
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact (inside K ht j).mp hj (bad j)
  obtain ⟨x,hx⟩ := exists_point_mem A ((M.opens i).isOpen.isLocallyClosed.inter
    U.isOpen.isClosed_compl.isLocallyClosed) ne
  obtain ⟨z,rfl⟩ := u.surjective x
  have base : e z = (u.expMap z).left := congrFun (atGeneric_eq _) z
  have pt : (IsLocalRing.closedPoint ℂ) = (default : Spec (CommRingCat.of ℂ)) := Subsingleton.elim _ _
  have hi : LandsIn (e z) (M.opens i) := landsIn_iff_mem.mpr (by rw [base, pt]; exact hx.1)
  obtain ⟨j,hj⟩ := gen i z hi
  exact hx.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by simpa only [base, pt] using (inside ℂ hi j).mpr hj⟩)

/-- A basepoint-free finite family in the image of theta evaluation defines
the corresponding algebraic projective map, with precisely those coordinates. -/
theorem exists_system_of_readings {I J : Type} [Finite J]
    {M : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice e M B χ a) (f : V → J → ℂ)
    (nz : ∀ z, ∃ j, f z j ≠ 0) (alg : ∀ j, (fun z ↦ f z j) ∈ (thetaEval h).range) :
    ∃ L : LineBundle A.left J, L.picClass = M.picClass ∧ L.IsLinearSystem ∧
      ∀ z, L.IsHomogeneousCoords (e z) (f z) := by
  choose s hs using alg
  have read (z i j) (hi : LandsIn (e z) (M.opens i)) :=
    (thetaEval_eq_iff h (s j) _).mp (hs j) i z (((h.hasFieldCoords z i).1).mp hi).ne_zero
  have gen := generates_of_exp u s (by
    intro i z hi
    obtain ⟨j,hj⟩ := nz z
    exact ⟨j, (read z i j hi).trans_ne (div_ne_zero hj (((h.hasFieldCoords z i).1).mp hi).ne_zero)⟩)
  obtain ⟨p, cls, hc⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (s j).property.1) (fun i K _ t ht ↦ by simpa using gen i K t (by simpa using ht))
  refine ⟨_, cls.symm, ProjSpace.isLinearSystem_hyperplaneBundle.pull p, fun z ↦ ?_⟩
  obtain ⟨i,hi⟩ := M.exists_landsIn (e z)
  have ha := ((h.hasFieldCoords z i).1).mp hi
  have coords := (hc i _ _ hi).smul ha
  convert coords using 1
  ext j
  change f z j = a z i * (s j).val i _ (e z)
  rw [read z i j hi]
  field_simp [ha.ne_zero]

/-- The first projective factor of a pure tensor of two basepoint-free
coordinate families is algebraic when the product is algebraic. -/
private theorem exists_factor_system {I J : Type} [Finite I] [Finite J]
    (f : V → I → ℂ) (g : V → J → ℂ) (hf : ∀ z, ∃ i, f z i ≠ 0) (hg : ∀ z, ∃ j, g z j ≠ 0)
    {M : LineBundle A.left (I × J)} (lin : M.IsLinearSystem)
    (prod : ∀ z, M.IsHomogeneousCoords (e z) (fun ij ↦ f z ij.1 * g z ij.2)) :
    ∃ L : LineBundle A.left I, L.IsLinearSystem ∧ ∀ z, L.IsHomogeneousCoords (e z) (f z) := by
  let S := Spec (CommRingCat.of ℂ)
  let Z := Limits.prod (ProjSpace J) S
  let X := Limits.prod (ProjSpace I) Z
  let q : X ⟶ Z := Limits.prod.snd
  let r : Z ⟶ S := Limits.prod.snd
  let N := (ProjSpace.hyperplaneBundle I).pull (Limits.prod.fst : X ⟶ ProjSpace I)
  let D := (ProjSpace.hyperplaneBundle J).pull (Limits.prod.fst : Z ⟶ ProjSpace J)
  have en : N.IsProjEmbedding q := isProjEmbedding_projSpace
  have ed : D.IsProjEmbedding r := isProjEmbedding_projSpace
  let T : Over S := Over.mk (q ≫ r)
  choose y hy hyc using fun z ↦ ProjSpace.exists_isHomogeneousCoords
    (𝟙 S) (isUnit_iff_ne_zero.mpr (hg z).choose_spec)
  choose x hx hxc using fun z ↦ ProjSpace.exists_isHomogeneousCoords
    (y z) (isUnit_iff_ne_zero.mpr (hf z).choose_spec)
  let pt (z : V) : ComplexPoint T := Over.homMk (x z) (by
    change x z ≫ Limits.prod.snd ≫ Limits.prod.snd = 𝟙 S
    rw [← Category.assoc, hx z, hy z])
  have hc (z) : (N.mul (D.pull q)).IsHomogeneousCoords (pt z).left
      (fun ij ↦ f z ij.1 * g z ij.2) := by
    apply (hxc z).mul
    exact LineBundle.IsHomogeneousCoords.pull_iff.mpr (by rw [show x z ≫ q = y z from hx z]; exact hyc z)
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  simp only [atGeneric_eq] at prod ⊢
  obtain ⟨d, hd, _⟩ := sep.exists_map_of_coords (p := pt) lin (en.mul ed) prod hc
  refine ⟨N.pull d.left, en.isLinearSystem.pull _, fun z ↦ ?_⟩
  apply LineBundle.IsHomogeneousCoords.pull_iff.mpr
  change N.IsHomogeneousCoords ((u.expMap z ≫ d).left) _
  rw [hd z]
  exact hxc z

/-- A finite basis of theta functions of each degree at least two has no
common zero. Keeping its span will give every algebraic reading in that degree. -/
private theorem exists_generating_family {B : RealComplexForm V} {χ : V → ℂ}
    (h : IsAppellHumbert (L := u.lattice) B χ) [IsPosRiemann B] (n : ℕ) (hn : 1 < n) :
    ∃ (I : Type) (_ : Fintype I) (a : V → I → ℂ),
      (∀ i, (fun z ↦ a z i) ∈ RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B)) ∧
      (∀ z, ∃ i, a z i ≠ 0) ∧
      Submodule.span ℂ (Set.range fun i z ↦ a z i) =
        RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B) := by
  let T := RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B)
  have : IsPosRiemann (n • B) := IsPosRiemann.nsmul inferInstance (by omega)
  have : Module.Finite ℂ T := (h.nsmul n).finite_thetaSpace
  let b := Module.finBasis ℂ T
  refine ⟨_, inferInstance, fun z i ↦ (b i).val z, fun i ↦ (b i).property, ?_, ?_⟩
  · intro z
    obtain ⟨f, hf, nz⟩ := h.exists_mem_thetaSpace_nsmul_apply_ne_zero z n hn
    by_contra! bad
    let p : T := ⟨f,hf⟩
    have eqn := congrArg (fun t : T ↦ t.val z) (b.sum_repr p)
    apply nz
    change (∑ i, (b.repr p i) • b i).val z = f z at eqn
    rw [Submodule.coe_sum, Finset.sum_apply] at eqn
    simpa only [SetLike.val_smul, Pi.smul_apply, bad, smul_zero, Finset.sum_const_zero] using eqn.symm
  · change Submodule.span ℂ (Set.range (T.subtype ∘ b)) = T
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- On the given algebraic torus, every positive Appell–Humbert type has a
complete algebraic system in degree n ≥ 2. The auxiliary projective system
can have any polarization. -/
theorem exists_algebraic_theta_power {J : Type} {N : LineBundle A.left J}
    {B H : RealComplexForm V} {χ ψ : V → ℂ} {a : V → J → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (target : IsAppellHumbert (L := u.lattice) H ψ) [IsPosRiemann H] (n : ℕ) (hn : 1 < n) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I) (f : V → I → ℂ)
      (c : HasThetaCoords u.lattice e L (n • H) (ψ ^ n) f),
      RealComplexForm.thetaSpace (L := u.lattice) (ψ ^ n) (n • H) ≤ (thetaEval c).range := by
  classical
  have pos : ∀ᶠ m : ℕ in Filter.atTop, IsPosRiemann (B + -((m : ℝ)⁻¹ • H)) := by
    have t := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const H
    rw [show (0 : ℝ) • H = 0 by ext x y; simp] at t
    exact t.eventually (IsPosRiemann.eventually_add_neg (L := u.lattice) (B := B))
  obtain ⟨m, hm, hm0⟩ := (pos.and (Filter.eventually_ne_atTop 0)).exists
  let C := m • B + -H
  let ξ := χ ^ m * ψ⁻¹
  have : IsPosRiemann C := by
    have heq : m • (B + -((m : ℝ)⁻¹ • H)) = C := by
      ext x y
      simp only [C, smul_apply, add_apply, neg_apply]
      simp [smul_add, hm0]
    exact heq ▸ hm.nsmul hm0
  have hC : IsAppellHumbert (L := u.lattice) C ξ := (aux.isAppellHumbert.nsmul m).add target.neg
  obtain ⟨I, fi, f, hf, nf, span⟩ := exists_generating_family u target n hn
  obtain ⟨K, fk, g, hg, ng, _⟩ := exists_generating_family u hC n hn
  let d := n * m
  have hd : d ≠ 0 := Nat.mul_ne_zero (by omega) hm0
  have : IsPosRiemann (d • B) := IsPosRiemann.nsmul inferInstance hd
  have par' : (N.pow d).picClass.ParallelogramLaw := by
    intro T x y
    have heq := congrArg (d • ·) (par x y)
    simpa [LineBundle.picClass_pow, Pic.atPoint, smul_add, smul_comm d (2 : ℕ)] using heq
  have ran := thetaSpace_le_range_of_parallelogram u (aux.pow d) par'
  have alg (ij : I × K) : (fun z ↦ f z ij.1 * g z ij.2) ∈ (thetaEval (aux.pow d)).range := by
    apply ran
    have law := thetaSpace.mul (hf ij.1) (hg ij.2)
    have forms : n • H + n • C = d • B := by
      unfold C d
      ext x y
      simp only [smul_apply, add_apply, neg_apply]
      simp [smul_add, mul_smul]
    rw [forms] at law
    refine ⟨law.1, fun l hl z ↦ ?_⟩
    have eqn := law.2 l hl z
    change f (z+l) ij.1 * g (z+l) ij.2 = _ at eqn ⊢
    rw [eqn]
    have mult : (ψ ^ n * ξ ^ n) l = (χ ^ d) l := by
      change ψ l ^ n * (χ l ^ m * (ψ l)⁻¹) ^ n = χ l ^ (n * m)
      rw [Nat.mul_comm n m, pow_mul, mul_pow, inv_pow]
      field_simp [target.ne_zero hl]
    rw [mult]
    rfl
  obtain ⟨M, _, lin, prod⟩ := exists_system_of_readings u (aux.pow d) (fun z (ij : I × K) ↦ f z ij.1 * g z ij.2)
    (fun z ↦ ⟨⟨(nf z).choose, (ng z).choose⟩, mul_ne_zero (nf z).choose_spec (ng z).choose_spec⟩) alg
  obtain ⟨L, linL, coords⟩ := exists_factor_system u f g nf ng lin prod
  let c : HasThetaCoords u.lattice e L (n • H) (ψ ^ n) f := ⟨linL, target.nsmul n, hf, coords⟩
  refine ⟨I, fi, L, f, c, ?_⟩
  rw [← span, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨coordSection linL i, thetaEval_coordSection c i⟩

section CompareTori

open CartesianMonoidalCategory Over

variable {A' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A']
  {I J : Type} [Finite I] [Finite J]
  {N : LineBundle A.left I} {M : LineBundle A'.left J}

/-- A positive algebraic theta system on the source suffices to realize a period
map into a projective target. Its tensor product with the pulled-back target
system is positive even when the map on the covers has a kernel. -/
theorem existsUnique_hom_of_thetaSystem {W : Type} [FinComplexSpace W]
    (v : Uniformisation A' W) (F : V →L[ℂ] W) (period : ∀ l ∈ u.lattice, F l ∈ v.lattice)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [pos : IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! f : A ⟶ A', IsAdditive f ∧ ∀ z, u.expMap z ≫ f = v.expMap (F z) := by
  obtain ⟨C, ψ, b, target, pos'⟩ := v.appell_humbert emb' par'
  let t := fun z : V ↦ atGeneric (O := ℂ) v.expMap (F z)
  have pull := target.pull (e' := t) (f := 𝟙 A'.left) F (fun _ ↦ (Category.comp_id _).symm) period
  have positive : IsPosRiemann (C.pullForm F + B) := by
    constructor
    intro x hx
    simp only [map_add, LinearMap.add_apply, riemannForm_pullForm, map_smul]
    apply add_pos_of_nonneg_of_pos _ (pos.riemannForm_pos x hx)
    by_cases hz : F x = 0
    · simp [hz]
    · exact (pos'.riemannForm_pos _ hz).le
  obtain ⟨K, _, L, θ, coords, complete⟩ :=
    exists_algebraic_theta_power u aux par (pull.isAppellHumbert.add aux.isAppellHumbert) 2 (by decide)
  let g (z : V) (j : Fin 2 → J) := ∏ i, b (F z) (j i)
  let h (z : V) (j : Fin 2 → I) := ∏ i, a z (j i)
  have ng (z : V) : ∃ j, g z j ≠ 0 := ((target.pow 2).hasFieldCoords (F z)).exists_ne_zero
  have nh (z : V) : ∃ j, h z j ≠ 0 := ((aux.pow 2).hasFieldCoords z).exists_ne_zero
  obtain ⟨D, _, system, read⟩ := exists_system_of_readings u coords
    (fun z (ij : (Fin 2 → J) × (Fin 2 → I)) ↦ g z ij.1 * h z ij.2)
    (fun z ↦ ⟨((ng z).choose, (nh z).choose), mul_ne_zero (ng z).choose_spec (nh z).choose_spec⟩)
    (fun ij ↦ complete (by
      rw [nsmul_add (C.pullForm F) B, mul_pow]
      exact thetaSpace.mul ((pull.pow 2).mem_thetaSpace ij.1) ((aux.pow 2).mem_thetaSpace ij.2)))
  obtain ⟨S, lin, hc⟩ := exists_factor_system u g h ng nh system read
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  obtain ⟨f, mark, _⟩ := sep.exists_map_of_coords (p := fun z ↦ v.expMap (F z)) lin (emb'.pow two_ne_zero)
    (fun z ↦ by simpa only [atGeneric_eq] using hc z)
    (fun z ↦ by simpa only [atGeneric_eq] using (target.pow 2).hasFieldCoords (F z))
  refine ⟨f, ⟨isAdditive_of_universal ?_, mark⟩, fun g hg ↦ sep.hom_ext (fun z ↦ (hg.2 z).trans (mark z).symm)⟩
  have : Smooth (MonoidalCategoryStruct.tensorObj A A).hom := by
    rw [tensorObj_hom]
    infer_instance
  apply (isSeparatingFamily_atGeneric_of_surjective
    (homEquivToProd.symm.surjective.comp (u.surjective.prodMap u.surjective))).hom_ext
  rintro ⟨x, y⟩
  change lift (u.expMap x) (u.expMap y) ≫ _ = lift (u.expMap x) (u.expMap y) ≫ _
  simp only [← Category.assoc, comp_add, lift_fst, lift_snd]
  rw [← map_add, mark, map_add, map_add, mark, mark]

/-- A complex linear map taking periods to periods induces a unique algebraic
homomorphism between projectively uniformised abelian varieties. Tensoring
the pulled-back target coordinates with those of the source gives a positive
form even when the linear map has a kernel. -/
theorem existsUnique_hom_of_periodMap {W : Type} [FinComplexSpace W]
    (v : Uniformisation A' W) (F : V →L[ℂ] W) (period : ∀ l ∈ u.lattice, F l ∈ v.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! f : A ⟶ A', IsAdditive f ∧ ∀ z, u.expMap z ≫ f = v.expMap (F z) := by
  obtain ⟨B, χ, a, aux, pos⟩ := u.appell_humbert emb par
  exact existsUnique_hom_of_thetaSystem u v F period aux par emb' par'

end CompareTori

#print axioms existsUnique_hom_of_periodMap

end ERH.VacuumDescent.CubicalFibreModel
