import Research.Geometry.CMThetaAlgebraic
import Lib.Adelic.Adeles.Basic
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-! Isogenies and order-linear endomorphisms of complex abelian varieties with ideal periods. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety
open scoped Classical nonZeroDivisors

variable {E : Type} [Field E] [CMType E]
  {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B]

/-- The universal property lifts an algebraic homomorphism, and the lift maps the
actual period lattices to each other. -/
theorem exists_period_lift {X Y : Type} [FinComplexSpace X] [FinComplexSpace Y]
    (u : Uniformisation A X) (v : Uniformisation B Y) (f : A ⟶ B) [IsAdditive f] :
    ∃ F : X →L[ℂ] Y, (∀ z, u.expMap z ≫ f = v.expMap (F z)) ∧
      ∀ z ∈ u.lattice, F z ∈ v.lattice := by
  obtain ⟨F,hF⟩ := v.universal ((IsAddMonHom.addMonoidHom f _).comp u.expMap)
    ((u.immersive 0).1.comp_hom f.left)
  have he (z) : u.expMap z ≫ f = v.expMap (F z) := (hF z).symm
  refine ⟨F,he,fun z hz ↦ ?_⟩
  rw [v.eq_zero_iff, ← he, (u.eq_zero_iff _).mp hz]
  exact map_zero (IsAddMonHom.addMonoidHom f _)

local notation "V" => (InfinitePlace E × Unit → ℂ)
local notation "Frac" => FractionalIdeal (𝓞 E)⁰ E

/-- Even a nonintegral ideal contains the absolute norm of its numerator. -/
private theorem exists_pos_nat_mem (I : Frac) (hI : I ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n : E) ∈ I := by
  refine ⟨Ideal.absNorm I.num, Nat.pos_of_ne_zero ?_, I.num_le ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact FractionalIdeal.num_eq_zero_iff.not.mpr hI
  · exact (IsLocalization.mem_coeSubmodule _ _).mpr ⟨_, I.num.absNorm_mem, map_natCast _ _⟩

variable [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
  {ι κ : Type} [Finite ι] [Finite κ] {N : LineBundle A.left ι} {M : LineBundle B.left κ}

/-- Clear the inclusion of two fractional ideals by a positive integer in `J / I`.
The resulting map of covers algebraizes, and the marking proves order-linearity. -/
theorem exists_order_hom_of_ideal_periods
    (u : Uniformisation A V) (v : Uniformisation B V)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding B.hom) (par' : M.picClass.ParallelogramLaw)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (act' : ∀ (a : 𝓞 E) z, v.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • v.expMap z)
    (I J : Fracˣ)
    (lat : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a)
    (lat' : ∀ z, z ∈ v.lattice ↔ ∃ a ∈ (J : Frac), z = fun w ↦ Φ w.1 a) :
    ∃ (n : ℕ) (f : A ⟶ B), 0 < n ∧ IsLinear (R := 𝓞 E) f ∧
      ∀ z, u.expMap z ≫ f = n • v.expMap z := by
  obtain ⟨n,hn,h⟩ := exists_pos_nat_mem ((J : Frac) / (I : Frac)) (div_ne_zero J.ne_zero I.ne_zero)
  let F := n • ContinuousLinearMap.id ℂ V
  have hF (z) (hz : z ∈ u.lattice) : F z ∈ v.lattice := by
    obtain ⟨a,ha,rfl⟩ := (lat z).mp hz
    refine (lat' _).mpr ⟨_, (FractionalIdeal.mem_div_iff_of_ne_zero I.ne_zero).mp h _ ha, ?_⟩
    funext w
    change n • Φ w.1 a = Φ w.1 (n * a)
    rw [nsmul_eq_mul, map_mul, map_natCast]
  obtain ⟨f,⟨hf,mark⟩,-⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap
    u v F hF emb par emb' par'
  have he (z) : u.expMap z ≫ f = n • v.expMap z := (mark z).trans (map_nsmul _ _ _)
  refine ⟨n,f,hn,?_,he⟩
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine ⟨fun a ↦ sep.hom_ext fun z ↦ ?_⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← act, he, act',
    ModuleObj.comp_smul, he, smul_comm]

/-- Two projective CM uniformisations with the same marked type are isogenous by
order-linear scheme maps. Both composites are the same positive multiplication. -/
theorem exists_order_isogenies_of_ideal_periods
    (u : Uniformisation A V) (v : Uniformisation B V)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding B.hom) (par' : M.picClass.ParallelogramLaw)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (act' : ∀ (a : 𝓞 E) z, v.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • v.expMap z)
    (I J : Fracˣ)
    (lat : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a)
    (lat' : ∀ z, z ∈ v.lattice ↔ ∃ a ∈ (J : Frac), z = fun w ↦ Φ w.1 a) :
    ∃ (m : ℕ) (f : A ⟶ B) (g : B ⟶ A), 0 < m ∧ IsLinear (R := 𝓞 E) f ∧
      IsLinear (R := 𝓞 E) g ∧ f ≫ g = m • 𝟙 A ∧ g ≫ f = m • 𝟙 B := by
  obtain ⟨n,f,hn,hf,ef⟩ := exists_order_hom_of_ideal_periods u v emb par emb' par' act act' I J lat lat'
  obtain ⟨k,g,hk,hg,eg⟩ := exists_order_hom_of_ideal_periods v u emb' par' emb par act' act J I lat' lat
  refine ⟨n*k,f,g,Nat.mul_pos hn hk,hf,hg,?_,?_⟩
  · have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
    rw [atGeneric_eq] at sep
    apply sep.hom_ext
    intro z
    rw [← Category.assoc, ef, nsmul_comp, eg, comp_nsmul, Category.comp_id, mul_smul]
  · have sep := isSeparatingFamily_atGeneric_of_surjective v.surjective
    rw [atGeneric_eq] at sep
    apply sep.hom_ext
    intro z
    rw [← Category.assoc, eg, nsmul_comp, ef, comp_nsmul, Category.comp_id, Nat.mul_comm, mul_smul]

private def periodVector (x : E) : V := fun w ↦ Φ w.1 x

private def diagonal (x : E) : V →L[ℂ] V :=
  ContinuousLinearMap.pi fun w ↦ Φ w.1 x • ContinuousLinearMap.proj w

private theorem diagonal_periodVector (a b : E) :
    diagonal a (periodVector b) = periodVector (a * b) :=
  funext fun w ↦ (map_mul (Φ w.1) a b).symm

omit [ModuleObj (𝓞 E) A] in
/-- Compute the multiplier on the ideal by evaluating at one nonzero period. Clearing
`x / n` uses only commutation with integers of `E`, not a field action on the variety. -/
private theorem scalar_of_lattice_map (u : Uniformisation A V) (I : Fracˣ)
    (lat : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a)
    (F : V →L[ℂ] V) (hF : ∀ z ∈ u.lattice, F z ∈ u.lattice)
    (comm : ∀ (a : 𝓞 E) z, F (diagonal (a : E) z) = diagonal (a : E) (F z)) :
    ∃ a : 𝓞 E, ∀ z, F z = diagonal (a : E) z := by
  obtain ⟨n,hn,hnI⟩ := exists_pos_nat_mem (I : Frac) I.ne_zero
  have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨b,_,hb⟩ := (lat _).mp (hF (periodVector (n : E)) ((lat _).mpr ⟨_,hnI,rfl⟩))
  change F (periodVector (n : E)) = periodVector b at hb
  let t := b / n
  have hv (x : E) : F (periodVector x) = periodVector (t * x) := by
    obtain ⟨a,d,hd,h⟩ := IsFractionRing.div_surjective (𝓞 E) (x / n)
    have hd' : (d : E) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 E) E)
      (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    have q : (d : E) * x = (a : E) * n := (mul_comm _ _).trans ((div_eq_div_iff hd' hn').mp h).symm
    have he : diagonal (d : E) (F (periodVector x)) = diagonal (d : E) (periodVector (t * x)) := by
      rw [← comm, diagonal_periodVector, q, ← diagonal_periodVector, comm, hb,
        diagonal_periodVector, diagonal_periodVector]
      apply congrArg periodVector
      rw [mul_left_comm, q]
      dsimp [t]
      field_simp
    funext w
    exact mul_left_cancel₀ ((map_ne_zero_iff (Φ w.1) (Φ w.1).injective).mpr hd') (congrFun he w)
  have ht : t ∈ (I : Frac) / (I : Frac) := by
    apply (FractionalIdeal.mem_div_iff_of_ne_zero I.ne_zero).mpr
    intro x hx
    have hx' := hF (periodVector x) ((lat _).mpr ⟨x,hx,rfl⟩)
    rw [hv] at hx'
    obtain ⟨y,hy,he⟩ := (lat _).mp hx'
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    have hxy : t * x = y := (Φ w).injective (congrFun he (w,()))
    exact hxy.symm ▸ hy
  rw [div_self I.ne_zero] at ht
  obtain ⟨c,hc⟩ := (FractionalIdeal.mem_one_iff _).mp ht
  have eq : F.toLinearMap.restrictScalars ℝ = (diagonal (c : E)).toLinearMap.restrictScalars ℝ := by
    apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := u.lattice))
    intro z hz
    obtain ⟨x,_,rfl⟩ := (lat z).mp hz
    change F (periodVector x) = diagonal (c : E) (periodVector x)
    rw [hv, diagonal_periodVector, ← hc]
  exact ⟨c,fun z ↦ DFunLike.congr_fun eq z⟩

/-- On an ideal uniformisation the centralizer of the order among algebraic
endomorphisms is exactly the order. The analytic lift is supplied by uniformisation. -/
theorem exists_scalar_of_ideal_periods (u : Uniformisation A V)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (I : Fracˣ) (lat : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a)
    (t : A ⟶ A) [IsLinear (R := 𝓞 E) t] : ∃ a : 𝓞 E, t = a • 𝟙 A := by
  obtain ⟨F,he,hF⟩ := exists_period_lift u u t
  have hact (a : 𝓞 E) (z) : u.expMap (diagonal (a : E) z) = a • u.expMap z := act a z
  have comm (a : 𝓞 E) : F.comp (diagonal (a : E)) = (diagonal (a : E)).comp F := by
    apply u.linear_ext
    intro z
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← he, hact,
      IsLinear.smul_comp, he, hact]
  obtain ⟨a,ha⟩ := scalar_of_lattice_map u I lat F hF (fun a z ↦ DFunLike.congr_fun (comm a) z)
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine ⟨a,sep.hom_ext fun z ↦ ?_⟩
  rw [he, ha, hact, ModuleObj.comp_smul, Category.comp_id]

#print axioms exists_period_lift
#print axioms exists_order_hom_of_ideal_periods
#print axioms exists_order_isogenies_of_ideal_periods
#print axioms exists_scalar_of_ideal_periods
end TorsionFields.Geometry.CMModel
