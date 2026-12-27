import Research.Geometry.KernelProjector

/-! Descent of split monomials through the point stabilizer, before and after
base change. No algebraicity hypothesis on the equivariant families is needed. -/
noncomputable section
namespace TorsionFields.Geometry.KernelProjector
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical Pointwise TensorProduct

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)}

/-- The full stabilizer is important here: a transcendental value is moved by
negating a transcendence basis containing it. -/
theorem exists_of_stabilizer_fixed (i : Emb K) (z : ℂ)
    (h : ∀ g : Aut, g • i = i → g z = z) : ∃ a : K, i a = z := by
  let := i.toAlgebra
  have fixed (g : Gal(ℂ/K)) : g z = z :=
    h g.toRingEquiv.toRatAlgEquiv (AlgHom.ext fun x => g.commutes x)
  have hz : IsAlgebraic K z := by
    by_contra ht
    have hs : AlgebraicIndepOn K id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (x := fun j : ({z} : Set ℂ) => (j : ℂ)) ⟨z,rfl⟩).mpr ht
    obtain ⟨B,hB,hv⟩ := exists_isTranscendenceBasis_superset hs
    let v : B → ℂ := Subtype.val
    let j : B := ⟨z,hB rfl⟩
    let neg : MvPolynomial B K →ₐ[K] MvPolynomial B K := MvPolynomial.aeval fun k => -MvPolynomial.X k
    have hn : neg.comp neg = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [neg]
    let e := AlgEquiv.ofAlgHom neg neg hn hn
    let f := hv.1.aevalEquiv
    let u := (f.symm.trans e).trans f
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
    let t := IsAlgClosure.equivOfEquiv ℂ ℂ u.toRingEquiv
    have ht' (x : K) : t (algebraMap K ℂ x) = algebraMap K ℂ x := by
      rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range v)) ℂ x]
      exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ u.toRingEquiv _).trans
        (congrArg (algebraMap (Algebra.adjoin K (Set.range v)) ℂ) (u.commutes x))
    have he := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ u.toRingEquiv (f (MvPolynomial.X j))
    change t (f (MvPolynomial.X j) : ℂ) = (f (e (f.symm (f (MvPolynomial.X j)))) : ℂ) at he
    rw [f.symm_apply_apply] at he
    have hm : t z = -z := by simpa [f,e,neg,j] using he
    exact (Transcendental.ne_zero ht) (neg_eq_self.mp (hm.symm.trans (fixed { t with commutes' := ht' })))
  exact IntermediateField.mem_bot.mp
    ((mem_iff_fixed_complex (⊥ : IntermediateField K ℂ) hz).mpr fun g _ => fixed g)

section Tensor
variable {A V W : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]

private def coords (A V : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V] :
    A ⊗[ℚ] V ≃ₗ[ℚ] (Module.Free.ChooseBasisIndex ℚ A →₀ V) :=
  (TensorProduct.congr (Module.Free.chooseBasis ℚ A).repr (LinearEquiv.refl ℚ V)).trans
    (TensorProduct.finsuppScalarLeft ℚ V _)

private lemma coords_map (f : V →ₗ[ℚ] W) (x : A ⊗[ℚ] V) (k : Module.Free.ChooseBasisIndex ℚ A) :
    coords A W (TensorProduct.map LinearMap.id f x) k = f (coords A V x k) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a b =>
    simp only [coords, LinearEquiv.trans_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.finsuppScalarLeft_apply_tmul,
      Finsupp.sum, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.single_apply, map_smul, apply_ite f, map_zero]

/-- Scalar extension commutes with the stabilizer test, including for an
infinite-dimensional left factor such as a completion of the rationals. -/
theorem exists_tensor_of_stabilizer_fixed (i : Emb K) (x : A ⊗[ℚ] ℂ)
    (h : ∀ g : Aut, g • i = i → TensorProduct.map LinearMap.id g.toLinearMap x = x) :
    ∃ a : A ⊗[ℚ] K, TensorProduct.map LinearMap.id i.toLinearMap a = x := by
  obtain ⟨r, hr⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i.injective)
  refine ⟨TensorProduct.map LinearMap.id r x, ?_⟩
  apply (coords A ℂ).injective
  ext k
  obtain ⟨a, ha⟩ := exists_of_stabilizer_fixed i (coords A ℂ x k) (fun g hg => by
    change g.toLinearMap (coords A ℂ x k) = _
    rw [← coords_map, h g hg])
  rw [coords_map, coords_map, ← ha]
  exact congrArg i (DFunLike.congr_fun hr a)

end Tensor

private lemma units_of_val_inv {A B : Type} [CommMonoid A] [CommMonoid B] (f : A →* B)
    (hf : Function.Injective f) (z : Bˣ) (h : ∃ x, f x = z.val) (h' : ∃ y, f y = z⁻¹.val) :
    ∃ a : Aˣ, Units.map f a = z := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  have he : x * y = 1 := hf (by rw [map_mul, hx, hy, Units.mul_inv, map_one])
  exact ⟨Units.mkOfMulEqOne x y he, Units.ext hx⟩

theorem atEmbedding_injective (v : Place ℚ) (i : Emb K) : Function.Injective (atEmbedding v i) :=
  Units.map_injective (Module.Flat.lTensor_preserves_injective_linearMap
    (M := v.adicCompletion ℚ) i.toLinearMap i.injective)

private lemma global_fixed (i : Emb K) (z : ℂˣ)
    (h : ∀ g : Aut, g • i = i → Units.map g.toAlgHom.toMonoidHom z = z) :
    ∃ a : Kˣ, Units.map i.toMonoidHom a = z := by
  refine units_of_val_inv _ i.injective z (exists_of_stabilizer_fixed i _ ?_)
    (exists_of_stabilizer_fixed i _ ?_)
  · exact fun g hg => congrArg Units.val (h g hg)
  · intro g hg
    exact congrArg Units.val ((map_inv _ z).trans (congrArg Inv.inv (h g hg)))

private lemma local_fixed (v : Place ℚ) (i : Emb K) (z : (Local v ℂ)ˣ)
    (h : ∀ g : Aut, g • i = i → tensorAut g v z = z) : ∃ a, atEmbedding v i a = z := by
  refine units_of_val_inv _ (Module.Flat.lTensor_preserves_injective_linearMap
    (M := v.adicCompletion ℚ) i.toLinearMap i.injective) z
    (exists_tensor_of_stabilizer_fixed i z.val ?_) (exists_tensor_of_stabilizer_fixed i z⁻¹.val ?_)
  · exact fun g hg => congrArg Units.val (h g hg)
  · intro g hg
    exact congrArg Units.val ((map_inv (tensorAut g v) z).trans (congrArg Inv.inv (h g hg)))

variable (P : KernelProjector S)

private lemma H_descends {A B : Type} [CommGroup A] [CommGroup B] (e : Emb K → A →* B)
    (f : Aut → B →* B) (hi : ∀ i, Function.Injective (e i))
    (he : ∀ g i a, f g (e i a) = e (g • i) a)
    (hs : ∀ i z, (∀ g, g • i = i → f g z = z) → ∃ a, e i a = z)
    (z : Emb K → B) (hz : ∀ (g : Aut) i, z (g • i) = f g (z i)) :
    ∃! a : A, ∀ i, e i a = P.H z i := by
  let i : Emb K := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := hs i (P.H z i) fun g hg => by rw [← P.H_equivariant f z hz, hg]
  refine ⟨a, fun j => ?_, fun b hb => hi i ((hb i).trans ha.symm)⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Aut i j
  rw [← he, ha, P.H_equivariant f z hz]

/-- A single element of the number field gives every projected coordinate. -/
theorem H_global (z : Emb K → ℂˣ)
    (hz : ∀ (g : Aut) i, z (g • i) = Units.map g.toAlgHom.toMonoidHom (z i)) :
    ∃! a : Kˣ, ∀ i : Emb K, Units.map i.toMonoidHom a = P.H z i :=
  P.H_descends (fun i => Units.map i.toMonoidHom) (fun g => Units.map g.toAlgHom.toMonoidHom)
    (fun i => Units.map_injective i.injective) (fun _ _ _ => rfl) global_fixed z hz

/-- The same descent over the whole local tensor block, not just one prolongation. -/
theorem H_local (v : Place ℚ) (z : Emb K → (Local v ℂ)ˣ)
    (hz : ∀ (g : Aut) i, z (g • i) = tensorAut g v (z i)) :
    ∃! a : (Local v K)ˣ, ∀ i : Emb K, atEmbedding v i a = P.H z i :=
  P.H_descends (atEmbedding v) (fun g => tensorAut g v) (atEmbedding_injective v)
    (fun g => tensorAut_atEmbedding g v) (local_fixed v) z hz

#print axioms exists_of_stabilizer_fixed
#print axioms exists_tensor_of_stabilizer_fixed
#print axioms H_global
#print axioms H_local

end TorsionFields.Geometry.KernelProjector
