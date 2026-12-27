import Research.Geometry.TowerMatrixLimitJets
import Research.Geometry.TangentMatrixCoordinates

/-! Convergence of the whole return representation, without splitting it.
Germs at the reduction separate tangent vectors at the generic point. Their
first derivatives are controlled by order-two jets on the local model. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk TangentMatrix Rigidity.InverseSpectrum
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-- The order-two congruences give convergence of the derivative at every
function, including those on which the initial derivative vanishes. -/
theorem Disk.tendsto_dual_of_jets {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra ℤ_[p] R] {z : PrimeSpectrum R} (e : R →+* ℤ_[p]) (hz : z.asIdeal = RingHom.ker e)
    (t : R →+* DualNumber ℚ_[p]) (hred : (Dual.reduce ℚ_[p]).comp t = (algebraMap ℤ_[p] ℚ_[p]).comp e)
    (he : e.comp (algebraMap ℤ_[p] R) = RingHom.id ℤ_[p])
    (ht : t.comp (algebraMap ℤ_[p] R) = (Dual.base ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
    {I : Type*} {l : Filter I} {u : I → R →+* R} (hj : JetsTendstoId z l u) (x : R) :
    Tendsto (fun b => (t (u b x)).snd) l (𝓝 (t x).snd) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt ℚ_[p] (lt_min hε zero_lt_one)
  obtain ⟨hcε, hc1⟩ := lt_min_iff.mp hc'
  let δ : ℤ_[p] := ⟨c, hc1.le⟩
  have hδ : δ ≠ 0 := PadicInt.coe_eq_zero.not.mp (norm_pos_iff.mp hc)
  obtain ⟨k, hk⟩ := dual_jet_precision e hz t hred he ht 1 hδ
  filter_upwards [hj 2 k] with b hb
  obtain ⟨y, hy⟩ := hk _ (hb x)
  rw [one_mul, map_sub, TrivSqZeroExt.snd_sub] at hy
  rw [dist_eq_norm, hy, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hc.le (PadicInt.norm_le_one y)) hcε

namespace Model
variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {Z : Y.Pt D} (ι : D →+* ℚ_[p])

/-- In a finite-dimensional space, tests separating vectors span the whole
linear dual. This uses only finite linear combinations of convergent tests. -/
private lemma tendsto_of_separating_forms {V : Type} [AddCommGroup V] [Module D V]
    [FiniteDimensional D V] {I A : Type} {l : Filter I} {f : I → V} {w : V}
    (φ : A → Module.Dual D V) (hs : ∀ v, (∀ a, φ a v = 0) → v = 0)
    (h : ∀ a, Tendsto (fun b => ι (φ a (f b))) l (𝓝 (ι (φ a w)))) (L : Module.Dual D V) :
    Tendsto (fun b => ι (L (f b))) l (𝓝 (ι (L w))) := by
  let W : Submodule D (Module.Dual D V) := {
    carrier := {u | Tendsto (fun b => ι (u (f b))) l (𝓝 (ι (u w)))}
    zero_mem' := tendsto_const_nhds
    add_mem' := fun {u v} hu hv => by
      simp only [Set.mem_ofPred_eq, LinearMap.add_apply, map_add] at hu hv ⊢
      exact hu.add hv
    smul_mem' := fun c u hu => by
      simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul, map_mul] at hu ⊢
      exact hu.const_mul (ι c) }
  have hbot : W.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv => hs v fun a => ?_
    exact (Submodule.mem_dualCoannihilator v).mp hv (φ a) (h a)
  have htop : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hbot, Submodule.dualAnnihilator_bot]
  exact show L ∈ W from htop.symm ▸ Submodule.mem_top

/-- Restrict a generic tangent vector to a germ at a specialization. -/
private def specialForm {w : Y.X} (h : Y.tangentPoint Z ⤳ w) (x : Y.X.presheaf.stalk w) :
    Module.Dual D (Y.TangentSpace Z) where
  toFun v := v.val ((Y.X.presheaf.stalkSpecializes h).hom x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma specialForm_separates {w : Y.X} (h : Y.tangentPoint Z ⤳ w)
    (v : Y.TangentSpace Z) (hv : ∀ x, specialForm h x v = 0) : v = 0 := by
  let r := (Y.X.presheaf.stalkSpecializes h).hom
  have he : (dualHom v).comp r = (dualHom (0 : Y.TangentSpace Z)).comp r :=
    RingHom.ext fun x => TrivSqZeroExt.ext rfl (hv x)
  have hr : sp r ≫ Y.X.fromSpecStalk w = Y.X.fromSpecStalk (Y.tangentPoint Z) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  apply Y.tangentVector_map_injective Z
  dsimp only [tangentVector]
  rw [← hr, ← Category.assoc, ← Category.assoc, ← sp_comp, ← sp_comp, he]

/-- The derivative read on the pullback stalk is the embedded derivative of
the original vector, by functoriality of the maps out of the stalk spectra. -/
private lemma specialForm_eq {X : Scheme.{0}} {y : X} {q : X ⟶ Y.X}
    (h : Y.tangentPoint Z ⤳ q y) (v : Y.TangentSpace Z) (t : X.presheaf.stalk y →+* DualNumber ℚ_[p])
    (ht : sp t ≫ X.fromSpecStalk y ≫ q = (Y.tangentVector Z v).extendMap ι)
    (x : Y.X.presheaf.stalk (q y)) :
    (t ((q.stalkMap y).hom x)).snd = ι (specialForm h x v) := by
  let r := (Y.X.presheaf.stalkSpecializes h).hom
  have hr : sp r ≫ Y.X.fromSpecStalk (q y) = Y.X.fromSpecStalk (Y.tangentPoint Z) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have hq : sp (q.stalkMap y).hom ≫ Y.X.fromSpecStalk (q y) = X.fromSpecStalk y ≫ q :=
    Scheme.SpecMap_stalkMap_fromSpecStalk q
  have he : t.comp (q.stalkMap y).hom = (Dual.change ι 1).comp ((dualHom v).comp r) := by
    apply sp_inj
    rw [← cancel_mono (Y.X.fromSpecStalk (q y)), sp_comp, Category.assoc, hq, ht,
      sp_comp, sp_comp, Category.assoc, Category.assoc, hr]
    rfl
  have hx := congrArg TrivSqZeroExt.snd (RingHom.congr_fun he x)
  rw [RingHom.comp_apply, RingHom.comp_apply, Dual.change_snd, one_mul] at hx
  exact hx

variable {g : Spec (CommRingCat.of ℤ_[p]) ⟶ Base K}
  {z : Spec (CommRingCat.of ℤ_[p]) ⟶ pullback Y.π g} {y : ↥(pullback Y.π g)}
  {l : Filter (Y.returnSubmonoid Z)}

/-- All coefficient functionals of the tangent action converge, even when
the return representation is not known to be semisimple. -/
theorem tendsto_tangentForm_of_jets
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hzZ : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ Z.val)
    (hy : z (closedPoint ℤ_[p]) = y) (hU : ∀ b : Y.returnSubmonoid Z, Y.baseEnd g b.val y = y)
    (hj : JetsTendstoId (sectionPrime z y hy) l (fun b => loop (Y.baseEnd g b.val) y (hU b)))
    (v : Y.TangentSpace Z) (L : Module.Dual D (Y.TangentSpace Z)) :
    Tendsto (fun b => ι (L (Y.tangentAction Z b v))) l (𝓝 (ι (L v))) := by
  let X := pullback Y.π g
  let q := pullback.fst Y.π g
  have hs : Y.tangentPoint Z ⤳ q y := by
    have he := congrArg (fun f : Spec (CommRingCat.of ℚ_[p]) ⟶ Y.X => f (closedPoint ℚ_[p])) hzZ
    change q (z (sp (algebraMap ℤ_[p] ℚ_[p]) _)) = Z.val (sp ι _) at he
    rw [show sp ι (closedPoint ℚ_[p]) = closedPoint D from comap_closedPoint ι] at he
    rw [show Y.tangentPoint Z = _ from he.symm, ← hy]
    exact ((specializes_closedPoint _).map z.continuous).map q.continuous
  refine tendsto_of_separating_forms ι (specialForm hs) (specialForm_separates hs) ?_ L
  intro x
  obtain ⟨T, hT, ho, ht⟩ := (Y.tangentVector Z v).exists_pullback_tangent ι hz hzZ
  let t := Disk.tangentEval ht hy
  have ht' : sp t ≫ X.fromSpecStalk y ≫ q = (Y.tangentVector Z v).extendMap ι := by
    rw [← Category.assoc, show sp t ≫ X.fromSpecStalk y = T from Disk.sp_tangentEval ht hy]
    exact hT
  let : Algebra ℤ_[p] (X.presheaf.stalk y) := (stalkBase (pullback.snd Y.π g) y).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π g)
  have hlim := tendsto_dual_of_jets (sectionEval z y hy) rfl t (Disk.tangentEval_reduce ht hy)
    (RingHom.ext (sectionEval_stalkBase hz hy)) (Disk.tangentEval_stalkBase ht hy ho) hj
    ((q.stalkMap y).hom x)
  rw [specialForm_eq ι hs v t ht' x] at hlim
  refine hlim.congr fun b => specialForm_eq ι hs (Y.tangentAction Z b v)
    (t.comp (loop (Y.baseEnd g b.val) y (hU b))) ?_ x
  rw [sp_comp, Category.assoc, ← Category.assoc (sp (loop _ _ _)), loop_fromSpecStalk,
    Category.assoc, show Y.baseEnd g b.val ≫ q = q ≫ Y.ψ b.val from Y.baseEnd_fst _ _,
    ← Category.assoc (X.fromSpecStalk y), ← Category.assoc, ht', Vector.extendMap,
    Vector.extendMap, Y.tangentVector_action, Category.assoc]

variable {n : Type} [Fintype n] [DecidableEq n] (B : Module.Basis n D (Y.TangentSpace Z))

theorem tendsto_tangentMatrix_of_jets
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hzZ : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ Z.val)
    (hy : z (closedPoint ℤ_[p]) = y) (hU : ∀ b : Y.returnSubmonoid Z, Y.baseEnd g b.val y = y)
    (hj : JetsTendstoId (sectionPrime z y hy) l (fun b => loop (Y.baseEnd g b.val) y (hU b))) :
    Tendsto (fun b => (Y.tangentMatrix Z B b).map ι) l (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun j => ?_
  have he : ι (B.coord k (B j)) = (1 : Matrix n n ℚ_[p]) k j := by
    by_cases h : j = k
    · subst j; simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, Ne.symm h]
  rw [← he]
  simp only [Matrix.map_apply, tangentMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  exact tendsto_tangentForm_of_jets ι hz hzZ hy hU hj (B j) (B.coord k)

/-- At a degree-one prime the tower topology controls the entire matrix.
The section condition `hzZ` includes compatibility of the coefficient embedding
with the map of bases. -/
theorem tendsto_tangentMatrix_towerFilter [NumberField D] [Algebra K ℂ] [IsProper Y.π]
    (i : D →ₐ[K] ℂ) {v : Place K} {r : ℕ} [IsReduced (pullback Y.π g)]
    [IsDominant (Y.baseEnd g (primeId v ^ r))]
    (hv : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩) (hn : norm v = p) (hr : 0 < r)
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
    (hzZ : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ Z.val)
    (hy : z (closedPoint ℤ_[p]) = y)
    (he : EtaleAt (loop (Y.baseEnd g (primeId v ^ r)) y (fixed_reduction hzf hy))
      (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal))) :
    Tendsto (fun b => (Y.tangentMatrix Z B b).map ι)
      (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1) := by
  have hU (b : Y.returnSubmonoid Z) : Y.baseEnd g b.val y = y := by
    apply fixed_reduction _ hy
    apply section_fixed_of_act (j := 𝟙 (pullback Y.π g)) (e := ι) _ _ _
      (show Y.act b.val Z = Z from b.property)
    · rwa [Category.id_comp]
    · rwa [Category.id_comp]
    · rw [Category.id_comp, Category.comp_id]
  exact tendsto_tangentMatrix_of_jets ι B hz hzZ hy hU
    (jets_of_towerFilter i hv hn hr hz hzf hzZ hy he hd hU)

end Model

#print axioms Disk.tendsto_dual_of_jets
#print axioms Model.tendsto_tangentForm_of_jets
#print axioms Model.tendsto_tangentMatrix_of_jets
#print axioms Model.tendsto_tangentMatrix_towerFilter
end TorsionFields.Geometry
