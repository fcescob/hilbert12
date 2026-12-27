import Research.Geometry.KernelProjectorDescent

/-! The global and local endomorphisms on the unsplit torus, with a common
exponent and compatibility on the diagonal. -/
noncomputable section
namespace TorsionFields.Geometry.KernelProjector
open TorsionFields.Rigidity.CM
open scoped Classical Pointwise TensorProduct

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} (P : KernelProjector S)

private def descendMap {A B : Type} [CommGroup A] [CommGroup B] (e : Emb K → A →* B)
    (hi : ∀ i, Function.Injective (e i))
    (h : ∀ a, ∃ b, ∀ i, e i b = P.H (MonoidHom.pi e a) i) : A →* A where
  toFun a := (h a).choose
  map_one' := by
    let i : Emb K := IsAlgClosed.lift
    apply hi i
    rw [(h 1).choose_spec i, map_one, map_one, map_one]
    rfl
  map_mul' a b := by
    let i : Emb K := IsAlgClosed.lift
    apply hi i
    rw [(h _).choose_spec i, map_mul, map_mul, map_mul, (h a).choose_spec i, (h b).choose_spec i]
    rfl

/-- The descended endomorphism on rational points. -/
def globalMap : Kˣ →* Kˣ :=
  P.descendMap (fun i => Units.map i.toMonoidHom) (fun i => Units.map_injective i.injective)
    fun a => (P.H_global (fun i => Units.map i.toMonoidHom a) (fun _ _ => rfl)).exists

/-- The descended endomorphism on the entire block above a rational prime. -/
def localMap (v : Place ℚ) : (Local v K)ˣ →* (Local v K)ˣ :=
  P.descendMap (atEmbedding v) (atEmbedding_injective v)
    fun x => (P.H_local v (fun i => atEmbedding v i x)
      (fun g i => (tensorAut_atEmbedding g v i x).symm)).exists

theorem globalMap_apply (a : Kˣ) (i : Emb K) :
    Units.map i.toMonoidHom (P.globalMap a) = P.H (fun j => Units.map j.toMonoidHom a) i :=
  (P.H_global (fun j => Units.map j.toMonoidHom a) (fun _ _ => rfl)).exists.choose_spec i

theorem localMap_apply (v : Place ℚ) (x : (Local v K)ˣ) (i : Emb K) :
    atEmbedding v i (P.localMap v x) = P.H (fun j => atEmbedding v j x) i :=
  (P.H_local v (fun j => atEmbedding v j x)
    (fun g j => (tensorAut_atEmbedding g v j x).symm)).exists.choose_spec i

theorem globalMap_kernel (a : Kˣ) {n : Emb K → ℤ} (hn : n ∈ rowLattice S) :
    character (fun i : Emb K => Units.map i.toMonoidHom (P.globalMap a)) n = 1 := by
  simp only [globalMap_apply]
  exact P.H_kernel _ hn

theorem localMap_kernel (v : Place ℚ) (x : (Local v K)ˣ) {n : Emb K → ℤ} (hn : n ∈ rowLattice S) :
    character (fun i => atEmbedding v i (P.localMap v x)) n = 1 := by
  simp only [localMap_apply]
  exact P.H_kernel _ hn

/-- On equivariant families it suffices to check the original rows. -/
theorem H_eq_pow_of_equivariant {A : Type*} [CommGroup A] (f : Aut → A →* A) (z : Emb K → A)
    (he : ∀ (g : Aut) i, z (g • i) = f g (z i))
    (hz : ∀ B ∈ S, character z (indicator B) = 1) : P.H z = z ^ P.c := by
  apply P.H_eq_pow
  intro B hB g
  refine Eq.trans ?_ ((congrArg (f g) (hz B hB)).trans (map_one _))
  symm
  rw [character, map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun i => ?_
  simp only [MulAction.toPerm_apply, he, map_zpow, indicator, Set.smul_mem_smul_set_iff]

theorem globalMap_eq_pow (a : Kˣ)
    (ha : ∀ B ∈ S, character (fun i : Emb K => Units.map i.toMonoidHom a) (indicator B) = 1) :
    P.globalMap a = a ^ P.c := by
  let i : Emb K := IsAlgClosed.lift
  apply Units.map_injective (f := i.toMonoidHom) i.injective
  rw [P.globalMap_apply, P.H_eq_pow_of_equivariant (fun g => Units.map g.toAlgHom.toMonoidHom)
    _ (fun _ _ => rfl) ha, map_pow, Pi.pow_apply]

theorem localMap_eq_pow (v : Place ℚ) (x : (Local v K)ˣ)
    (hx : ∀ B ∈ S, character (fun i => atEmbedding v i x) (indicator B) = 1) :
    P.localMap v x = x ^ P.c := by
  let i : Emb K := IsAlgClosed.lift
  apply atEmbedding_injective v i
  rw [P.localMap_apply, P.H_eq_pow_of_equivariant (fun g => tensorAut g v) _
    (fun g j => (tensorAut_atEmbedding g v j x).symm) hx, map_pow, Pi.pow_apply]

theorem localMap_component (v : Place ℚ) (u : IdeleGroup K)
    (hu : ∀ B ∈ S, weightNorm (indicator B) v u = 1) :
    P.localMap v (component K v u) = component K v (u ^ P.c) := by
  rw [map_pow, P.localMap_eq_pow v _ hu]

/-- Projection before or after passage to a completion gives the same element. -/
theorem localMap_global (v : Place ℚ) (a : Kˣ) :
    P.localMap v (localFieldIdeleInclusion (K := ℚ) v a) =
      localFieldIdeleInclusion (K := ℚ) v (P.globalMap a) := by
  have he (j : Emb K) (b : Kˣ) : atEmbedding v j (localFieldIdeleInclusion (K := ℚ) v b) =
      diag v (Units.map j.toMonoidHom b) := by
    apply Units.ext
    exact Algebra.TensorProduct.map_tmul (AlgHom.id ℚ (v.adicCompletion ℚ)) j 1 b.val
  let i : Emb K := IsAlgClosed.lift
  apply atEmbedding_injective v i
  simp only [localMap_apply, he, globalMap_apply, H_map]

/-- Squaring gives a totally positive global point of the same kernel, at the
cost of replacing the common power by twice that power. -/
theorem globalMap_square (a : Kˣ) :
    (∀ σ : K →+* ℝ, 0 < σ (P.globalMap (a ^ 2)).val) ∧
    ∀ n ∈ rowLattice S, character (fun i : Emb K => Units.map i.toMonoidHom
      (P.globalMap (a ^ 2))) n = 1 := by
  refine ⟨fun σ => ?_, fun _ hn => P.globalMap_kernel _ hn⟩
  rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr (P.globalMap a).ne_zero)

#print axioms globalMap_kernel
#print axioms localMap_kernel
#print axioms globalMap_eq_pow
#print axioms localMap_eq_pow
#print axioms localMap_component
#print axioms localMap_global
#print axioms globalMap_square

end TorsionFields.Geometry.KernelProjector
