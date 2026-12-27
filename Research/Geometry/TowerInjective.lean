import Research.Geometry.ChartAxis

/-! A return with invertible integral Jacobian is injective on the entire
inverse tower. Only one finite level is split at a time. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IsLocalRing Disk Rigidity.Chart
open scoped PadicExtension

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D}

/-- Use a single embedding of the relative algebraic part for both points.
This preserves equalities with arbitrary common image, not just the center. -/
theorem injOn_act_fiber_of_split [IsProper Y.π] [Algebra.IsAlgebraic K D]
    {F Ω E : Type} [Field F] [Algebra K F] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field E] [Algebra K E] [IsAlgClosed E] {a b : Id K}
    (hP : (Set.range fun c => Y.act c P).Finite) (i : D →ₐ[K] F) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (l.comp i) P →
      ∃ R : Y.Pt F, Y.change l R = Q) (j : D →ₐ[K] E)
    (hi : Set.InjOn (Y.act a) (Y.act b ⁻¹' {Y.change i P})) :
    Set.InjOn (Y.act a) (Y.act b ⁻¹' {Y.change j P}) := by
  obtain ⟨i',t,hi',ht,hs⟩ := Y.exists_algebraic_fiber_lift_of_split hP i l hsplit j
  let k := (algebraicClosure K F).val
  have hmem {Q : Y.Pt (algebraicClosure K F)} (h : Y.act b (Y.change t Q) = Y.change j P) :
      Y.act b (Y.change k Q) = Y.change i P := by
    rw [← Y.change_act,← ht,Y.change_comp,(Y.change_injective t).eq_iff] at h
    rw [← Y.change_act,h,← Y.change_comp,show k.comp i' = i from hi']
  intro Q hQ R hR he
  obtain ⟨q,rfl⟩ := hs Q hQ
  obtain ⟨r,rfl⟩ := hs R hR
  rw [← Y.change_act,← Y.change_act,(Y.change_injective t).eq_iff] at he
  apply congrArg (Y.change t)
  apply Y.change_injective k
  exact hi (hmem hQ) (hmem hR) (by rw [← Y.change_act,← Y.change_act,he])

namespace SplitChart
variable {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] [DecidableEq J] (C : Y.SplitChart P ι v J) {a : Y.returnSubmonoid P}

/-- The integral inverse power series is defined at every centered point,
including points defined over highly ramified extensions. -/
theorem postcomp_injective_of_isUnit_jacobian {R : Type} [CommRing R] [IsLocalRing R]
    [Algebra ℤ_[p] R] [IsLocalHom (algebraMap ℤ_[p] R)] [IsAdicComplete (maximalIdeal R) R]
    (hu : IsUnit (jacobian (C.series a))) :
    Function.Injective (fun Q : CenteredPoint C.π C.y R =>
      Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  obtain ⟨G,hG,_,_,hinv⟩ := exists_inverse (C.constant a) hu
  have he (Q : CenteredPoint C.π C.y R) :
      C.chart.pointEquiv R (Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)) =
        evalMap (C.series a) (C.constant a) (C.chart.pointEquiv R Q) :=
    funext fun i => Subtype.ext (C.chart.pointEquiv_postcomp Q _ _ i)
  intro Q Q' h
  apply (C.chart.pointEquiv R).injective
  apply (evalMap_leftInverse (C.constant a) hG hinv).injective
  exact (he Q).symm.trans ((congrArg (C.chart.pointEquiv R) h).trans (he Q'))

variable [IsProper Y.π]

/-- On the local generic fiber, the Frobenius preimage condition forces
both points into the same integral chart. -/
theorem injOn_local_level_of_isUnit_jacobian {F : Type} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] [Algebra K F] (i : D →ₐ[K] F)
    (hi : i.toRingHom = (algebraMap ℚ_[p] F).comp ι) (n : ℕ)
    (hu : IsUnit (jacobian (C.series a))) :
    Set.InjOn (Y.act a.val) (Y.act (primeId v ^ n) ⁻¹' {Y.change i P}) := by
  intro Q hQ Q' hQ' he
  obtain ⟨q,rfl⟩ := C.exists_toGeneric_of_act_pow (R := PadicExtension.Integers p F) i hi n hQ
  obtain ⟨q',rfl⟩ := C.exists_toGeneric_of_act_pow (R := PadicExtension.Integers p F) i hi n hQ'
  apply congrArg (C.toGeneric i hi)
  apply C.postcomp_injective_of_isUnit_jacobian hu
  apply C.toGeneric_injective i hi
  rw [C.toGeneric_postcomp,C.toGeneric_postcomp]
  exact he

variable [Algebra.IsAlgebraic K D]

/-- Injectivity on an arbitrary geometric level, independently of the
embedding of the coefficient field used to define its center. -/
theorem injOn_level_of_isUnit_jacobian {E : Type} [Field E] [Algebra K E] [IsAlgClosed E]
    (j : D →ₐ[K] E) (n : ℕ) (hu : IsUnit (jacobian (C.series a))) :
    Set.InjOn (Y.act a.val) (Y.act (primeId v ^ n) ⁻¹' {Y.change j P}) := by
  let : Algebra K ℚ_[p] := (ι.comp (algebraMap K D)).toAlgebra
  let d : D →ₐ[K] ℚ_[p] := ⟨ι,fun _ => rfl⟩
  obtain ⟨F,hF,_,_,hs⟩ := Y.exists_galois_split_fiber (primeId v ^ n)
    ((Y.finite_orbit_change d P).mpr C.finite_range_act)
    (Set.finite_empty (α := AlgebraicClosure ℚ_[p]))
  let i := (IsScalarTower.toAlgHom K ℚ_[p] F).comp d
  let l := F.val.restrictScalars K
  refine injOn_act_fiber_of_split C.finite_range_act i l ?_ j
    (C.injOn_local_level_of_isUnit_jacobian i rfl n hu)
  intro Q hQ
  apply hs Q
  rw [← Y.change_comp]
  exact hQ

/-- No diagonalization or simultaneous choice of a splitting field is needed. -/
theorem injOn_tower_of_isUnit_jacobian [Algebra K ℂ] (i : D →ₐ[K] ℂ)
    (hu : IsUnit (jacobian (C.series a))) :
    Set.InjOn (Y.act a.val) (Y.tower (Y.change i P) v) := by
  have hfix (m : ℕ) : Y.act (primeId v ^ m) (Y.change i P) = Y.change i P := by
    rw [← Y.change_act,show Y.act (primeId v ^ m) P = P from
      (Y.returnSubmonoid P).pow_mem C.fixed m]
  rintro Q ⟨n,hn⟩ R ⟨m,hm⟩ he
  apply C.injOn_level_of_isUnit_jacobian i (n + m) hu _ _ he
  · change Y.act (primeId v ^ (n + m)) Q = Y.change i P
    rw [pow_add,Y.act_mul,hn,hfix]
  · change Y.act (primeId v ^ (n + m)) R = Y.change i P
    rw [add_comm,pow_add,Y.act_mul,hm,hfix]

#print axioms injOn_act_fiber_of_split
#print axioms postcomp_injective_of_isUnit_jacobian
#print axioms injOn_local_level_of_isUnit_jacobian
#print axioms injOn_level_of_isUnit_jacobian
#print axioms injOn_tower_of_isUnit_jacobian
end SplitChart
end TorsionFields.Geometry.Model
