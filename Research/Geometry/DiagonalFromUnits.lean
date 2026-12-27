import Research.Geometry.WeightedUnits
import Research.Geometry.DiagonalKernelDescent

/-! Principal generators in a fixed ideal fibre have only finitely many Weil weights.
A single finite congruence test then controls all the tensor blocks simultaneously. -/

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField RayClass Filter Topology DiagonalKernel
open TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E]

/-- The global character before passing to the local tensor blocks. -/
def principalWeight [Algebra ℚ E] (j : Emb K → K →ₐ[ℚ] E) (n : Emb K → ℤ) : Kˣ →* Eˣ where
  toFun a := character (fun τ => Units.map (j τ).toMonoidHom a) n
  map_one' := by simp [character]
  map_mul' a b := by simp [character, mul_zpow, Finset.prod_mul_distrib]

lemma principalWeight_val [Algebra ℚ E] (j : Emb K → K →ₐ[ℚ] E) (n : Emb K → ℤ) (a : Kˣ) :
    (principalWeight j n a).val = ∏ τ, j τ a.val ^ n τ := by
  simp only [principalWeight, MonoidHom.coe_mk, OneHom.coe_mk, character, Units.coe_prod,
    Units.val_zpow_eq_zpow_val]
  rfl

lemma principalWeight_map [NumberField E] (i : Emb E) (j : Emb K → K →ₐ[ℚ] E)
    (hj : ∀ τ, i.comp (j τ) = τ) (n : Emb K → ℤ) (a : Kˣ) :
    Units.map i.toMonoidHom (principalWeight j n a) = principalWeight id n a := by
  apply Units.ext
  change i (principalWeight j n a).val = _
  rw [principalWeight_val, principalWeight_val, map_prod]
  exact Finset.prod_congr rfl fun τ _ => (map_zpow₀ i _ _).trans
    (congrArg (· ^ n τ) (DFunLike.congr_fun (hj τ) a.val))

/-- The actual products on units take values in the torsion of the integer ring of
one fixed splitting field. This bound applies also to signed integral weights. -/
theorem finite_principalWeight_units (n : Emb K → ℤ)
    (hn : ∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ n τ)) :
    (Set.range fun u : (𝓞 K)ˣ => principalWeight id n (integralUnitToFieldUnit u)).Finite := by
  let D := normalClosure ℚ K ℂ
  let : NumberField D := NumberField.of_module_finite ℚ _
  let j := (normalClosure.algHomEquiv ℚ K ℂ).symm
  have hj (τ : Emb K) : D.val.comp (j τ) = τ := j.symm_apply_apply τ
  let f : (𝓞 D)ˣ →* ℂˣ := (Units.map D.val.toMonoidHom).comp integralUnitToFieldUnit
  refine (Set.finite_range fun z : NumberField.Units.torsion D => f z.val).subset ?_
  rintro _ ⟨u, rfl⟩
  let z : (𝓞 D)ˣ := character (fun τ => Units.map
    (NumberField.RingOfIntegers.mapRingHom (j τ).toRingHom).toMonoidHom u) n
  have hz : integralUnitToFieldUnit z = principalWeight j n (integralUnitToFieldUnit u) := by
    simp only [z, principalWeight, MonoidHom.coe_mk, OneHom.coe_mk, character, map_prod, map_zpow]
    rfl
  have hf : f z = principalWeight id n (integralUnitToFieldUnit u) := by
    rw [← principalWeight_map D.val j hj, ← hz]
    rfl
  refine ⟨⟨z, (CommGroup.mem_torsion _).mpr ?_⟩, hf⟩
  obtain ⟨m, hm, hu⟩ := isOfFinOrder_iff_pow_eq_one.mp (hn u)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  apply NumberField.Units.coe_injective D
  apply D.val.injective
  change (f (z ^ m)).val = (f 1).val
  rw [map_pow, map_one, hf, Units.val_pow_eq_pow_val, principalWeight_val]
  exact hu

private lemma unit_ratio_of_same_ideal {a b : Kˣ}
    (h : toPrincipalIdeal (𝓞 K) K b = toPrincipalIdeal (𝓞 K) K a) :
    ∃ ε : (𝓞 K)ˣ, b = a * integralUnitToFieldUnit ε := by
  obtain ⟨ε, hε⟩ := (toPrincipalIdeal_eq_one_iff_mem_integralUnits (b / a)).mp
    (by rw [map_div, h, div_self'])
  exact ⟨ε, by rw [hε, mul_div_cancel]⟩

variable {B : Row K}

/-- Finiteness of the weighted values, not of the set of generators. -/
theorem finite_principalWeight_ideal (hB : B = Set.univ ∨ HalfRow B)
    (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    (principalWeight id (indicator B) '' {a | toPrincipalIdeal (𝓞 K) K a = I}).Finite := by
  have ht : ∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ indicator B τ) := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h, indicator]
    exact (isOfFinOrder_indicator_iff h).mpr hB
  by_cases ha : ∃ a : Kˣ, toPrincipalIdeal (𝓞 K) K a = I
  · obtain ⟨a, rfl⟩ := ha
    refine ((finite_principalWeight_units _ ht).image (principalWeight id (indicator B) a * ·)).subset ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨ε, rfl⟩ := unit_ratio_of_same_ideal hb
    exact ⟨_, ⟨ε, rfl⟩, (map_mul _ _ _).symm⟩
  · exact Set.finite_empty.subset fun _ ⟨a, h, _⟩ => (ha ⟨a, h⟩).elim

/-- No topology on the complex tensor factor is needed: descend to the finite
splitting field, and use all its completions above each rational place. -/
theorem isClosed_weightNorm_fibre (B : Row K) (b : ℂˣ) :
    IsClosed {u : IdeleGroup K | ∀ v, weightNorm (indicator B) v u = diag v b} := by
  let D := normalClosure ℚ K ℂ
  let : NumberField D := NumberField.of_module_finite ℚ _
  let j := (normalClosure.algHomEquiv ℚ K ℂ).symm
  have hj (τ : Emb K) : D.val.comp (j τ) = τ := j.symm_apply_apply τ
  by_cases h : ∃ u, ∀ v, weightNorm (indicator B) v u = diag v b
  · obtain ⟨u, hu⟩ := h
    obtain ⟨a, rfl, _⟩ := exists_localRow_eq D.val j hj hu
    convert isClosed_localRow_eq j B a.val using 1
    ext t
    constructor
    · intro ht
      obtain ⟨c, hc, he⟩ := exists_localRow_eq D.val j hj (B := B) (u := t) ht
      obtain rfl := Units.map_injective D.val.injective hc
      exact he
    · exact localRow_to_weightNorm D.val j hj (a := a)
  · have he : {u : IdeleGroup K | ∀ v, weightNorm (indicator B) v u = diag v b} = ∅ :=
      Set.eq_empty_of_forall_notMem (not_exists.mp h)
    rw [he]
    exact isClosed_empty

/-- All the weights of generators of one fractional ideal give a closed condition. -/
theorem isClosed_diagonal_principal_ideal (hB : B = Set.univ ∨ HalfRow B)
    (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    IsClosed {u : IdeleGroup K | ∃ a : Kˣ, toPrincipalIdeal (𝓞 K) K a = I ∧
      ∀ v, weightNorm (indicator B) v u = diag v (principalWeight id (indicator B) a)} := by
  convert (finite_principalWeight_ideal hB I).isClosed_biUnion
    (fun b _ => isClosed_weightNorm_fibre B b) using 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨_, ⟨a, ha, rfl⟩, he⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, he⟩ => ⟨a, ha, he⟩⟩

lemma weightNorm_principal_finite (B : Row K) (t : IdeleGroup K) (a : Kˣ)
    (ht : t.2 = (IdeleGroup.principalIdele K a).2) (v : Place ℚ) :
    weightNorm (indicator B) v t = diag v (principalWeight id (indicator B) a) := by
  have he (τ : Emb K) : atEmbedding v τ (component K v t) =
      diag v (Units.map τ.toMonoidHom a) := by
    rw [component_eq_of_finite_eq v (t := IdeleGroup.principalIdele K a) ht,
      ← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ), component,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      RelativeIdeleGroup.finiteComponent_principalIdele]
    apply Units.ext
    exact Algebra.TensorProduct.map_tmul (AlgHom.id ℚ (v.adicCompletion ℚ)) τ 1 a.val
  simp only [weightNorm, principalWeight, MonoidHom.coe_mk, OneHom.coe_mk, character,
    he, id_eq, map_prod, map_zpow]

private lemma principal_ideal_of_congruence {u : IdeleGroup K} {a : Kˣ} {m : FiniteModulus K}
    (ha : (u / IdeleGroup.principalIdele K a).2 ∈ finiteCongruenceSubgroup m) :
    toPrincipalIdeal (𝓞 K) K a = IdeleGroup.fractionalIdeal u := by
  have hi : u / IdeleGroup.principalIdele K a ∈ IdeleGroup.integralAtFinitePlaces := by
    apply (FiniteIdeleGroup.mem_integralSubgroup_iff _).mpr
    exact fun w => localHigherUnitGroup_le_integralUnits w _
      ((mem_finiteCongruenceSubgroup_iff _ _).mp ha w)
  rw [← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker, map_div,
    IdeleGroup.fractionalIdeal_principalIdele, div_eq_one] at hi
  exact hi.symm

/-- A *single* finite level excludes every incorrect global value. Even though a
principal approximant is tested only modulo `m`, its weight then agrees at every
rational place, with no independent local choices of a root of unity. -/
theorem exists_principalWeight_stabilizing_modulus (hB : B = Set.univ ∨ HalfRow B)
    (u : IdeleGroup K) :
    ∃ m : FiniteModulus K, ∀ a : Kˣ,
      (u / IdeleGroup.principalIdele K a).2 ∈ finiteCongruenceSubgroup m →
      ∀ v, weightNorm (indicator B) v u = diag v (principalWeight id (indicator B) a) := by
  let S := principalWeight id (indicator B) ''
    {a | toPrincipalIdeal (𝓞 K) K a = IdeleGroup.fractionalIdeal u}
  let F (b : ℂˣ) := {t : IdeleGroup K | ∀ v, weightNorm (indicator B) v t = diag v b}
  let bad := {b ∈ S | u ∉ F b}
  have hc : IsClosed (⋃ b ∈ bad, F b) :=
    ((finite_principalWeight_ideal hB _).subset (Set.sep_subset _ _)).isClosed_biUnion
      (fun b _ => isClosed_weightNorm_fibre B b)
  let g : FiniteIdeleGroup K → IdeleGroup K := fun t => (u.1, u.2 / t)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.div' continuous_id)
  have h1 : g 1 ∉ ⋃ b ∈ bad, F b := by
    rw [show g 1 = u by simp [g]]
    intro h
    obtain ⟨b, hb, he⟩ := Set.mem_iUnion₂.mp h
    exact hb.2 he
  obtain ⟨m, hm⟩ := exists_finiteCongruenceSubgroup_subset (hc.isOpen_compl.preimage hg) h1
  refine ⟨m, fun a ha => ?_⟩
  by_contra hn
  apply hm ha
  refine Set.mem_iUnion₂.mpr ⟨principalWeight id (indicator B) a,
    ⟨⟨a, principal_ideal_of_congruence ha, rfl⟩, hn⟩, ?_⟩
  apply weightNorm_principal_finite
  simp only [g, Prod.snd_div, div_div_cancel]

/-- Starting with any one generator of the common ideal, recover one global
unit correction from simultaneous finite congruences. -/
theorem exists_unit_of_principal_congruences (hB : B = Set.univ ∨ HalfRow B)
    (u : IdeleGroup K) (a : Kˣ) (ha : toPrincipalIdeal (𝓞 K) K a = IdeleGroup.fractionalIdeal u)
    (h : ∀ m : FiniteModulus K, ∃ b : Kˣ,
      (u / IdeleGroup.principalIdele K b).2 ∈ finiteCongruenceSubgroup m) :
    ∃ ε : (𝓞 K)ˣ, ∀ v, weightNorm (indicator B) v u =
      diag v (principalWeight id (indicator B) (a * integralUnitToFieldUnit ε)) := by
  obtain ⟨m, hm⟩ := exists_principalWeight_stabilizing_modulus hB u
  obtain ⟨b, hb⟩ := h m
  obtain ⟨ε, rfl⟩ := unit_ratio_of_same_ideal ((principal_ideal_of_congruence hb).trans ha.symm)
  exact ⟨ε, hm _ hb⟩

/-- The closure of the finite principal idèles passes the exact diagonal test. -/
theorem mem_diagonal_of_finite_principal_closure (hB : B = Set.univ ∨ HalfRow B)
    {u : IdeleGroup K}
    (hu : u.2 ∈ closure (Set.range fun a : Kˣ => (IdeleGroup.principalIdele K a).2)) :
    u ∈ diagonal (indicator B) := by
  obtain ⟨m, hm⟩ := exists_principalWeight_stabilizing_modulus hB u
  let g : FiniteIdeleGroup K → FiniteIdeleGroup K := fun x => u.2 / x
  have hg : Continuous g := continuous_const.div' continuous_id
  obtain ⟨_, h, a, rfl⟩ := mem_closure_iff.mp hu _ ((isOpen_finiteCongruenceSubgroup m).preimage hg)
    (by change u.2 / u.2 ∈ finiteCongruenceSubgroup m; rw [div_self']; exact Subgroup.one_mem _)
  exact ⟨_, hm a h⟩

/-- In a net with principal finite parts and error tending to one, the products
themselves eventually stabilize, not just their powers. The chosen generator
can be any generator of the limiting fractional ideal. -/
theorem principalWeight_stabilizes {ι : Type*} {l : Filter ι} [l.NeBot]
    (hB : B = Set.univ ∨ HalfRow B) (u : IdeleGroup K) (a : Kˣ)
    (ha : toPrincipalIdeal (𝓞 K) K a = IdeleGroup.fractionalIdeal u) (α : ι → Kˣ)
    (h : Tendsto (fun i => (u / IdeleGroup.principalIdele K (α i)).2) l (𝓝 1)) :
    ∃ ε : (𝓞 K)ˣ, let b := principalWeight id (indicator B) (a * integralUnitToFieldUnit ε)
                  (∀ᶠ i in l, principalWeight id (indicator B) (α i) = b) ∧
                    ∀ v, weightNorm (indicator B) v u = diag v b := by
  have hl (m : FiniteModulus K) :
      ∀ᶠ i in l, (u / IdeleGroup.principalIdele K (α i)).2 ∈ finiteCongruenceSubgroup m :=
    h.eventually ((isOpen_finiteCongruenceSubgroup m).eventually_mem (Subgroup.one_mem _))
  obtain ⟨ε, hε⟩ := exists_unit_of_principal_congruences hB u a ha fun m => by
    obtain ⟨i, hi⟩ := (hl m).exists
    exact ⟨α i, hi⟩
  obtain ⟨m, hm⟩ := exists_principalWeight_stabilizing_modulus hB u
  let v := rationalPrime ⟨2, Nat.prime_two⟩
  exact ⟨ε, (hl m).mono fun i hi => diag_injective v ((hm (α i) hi v).symm.trans (hε v)), hε⟩

#print axioms finite_principalWeight_units
#print axioms finite_principalWeight_ideal
#print axioms isClosed_diagonal_principal_ideal
#print axioms exists_principalWeight_stabilizing_modulus
#print axioms exists_unit_of_principal_congruences
#print axioms mem_diagonal_of_finite_principal_closure
#print axioms principalWeight_stabilizes

end TorsionFields.Geometry
