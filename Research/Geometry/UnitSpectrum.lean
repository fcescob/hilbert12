import Research.Geometry.UnitSpectrumVanishing
import Research.Geometry.UnitSpectrumConnected
import Research.Geometry.UnitSpectrumPrime

/-! Identification of the unit torus using the actual identity component
of the Zariski closure. The finite-place test is on the full base-changed
algebra, not on just one embedding or one residue coordinate. -/
noncomputable section
namespace TorsionFields.Geometry.UnitSpectrum
open NumberField PrimeSpectrum TorsionFields.Rigidity.CM
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- The irreducible locus of the saturated equations lies in the closure
by independence of characters. Conversely each equation vanishes throughout
the identity component because its character has finite image on units. -/
theorem component_eq : identityComponent K = zeroLocus (equations K : Set (Laurent K)) := by
  refine Set.Subset.antisymm (identityComponent_subset K) ?_
  let x : PrimeSpectrum (Laurent K) := ⟨equations K,equations_prime K⟩
  have h : IsPreconnected (zeroLocus (equations K : Set (Laurent K))) := by
    rw [← show closure {x} = _ from PrimeSpectrum.closure_singleton x]
    exact isPreconnected_singleton.closure
  refine h.subset_connectedComponentIn ?_ ?_
  · exact identityComponent_subset K (mem_connectedComponentIn (subset_closure (Set.mem_range_self _)))
  · rw [envelope,← zeroLocus_vanishingIdeal_eq_closure]
    exact zeroLocus_anti_mono (vanishingIdeal_le_equations K)

theorem component_ideal : vanishingIdeal (identityComponent K) = equations K := by
  rw [component_eq,vanishingIdeal_zeroLocus_eq_radical,(equations_prime K).radical]

variable {K}

theorem factors_component_iff {A : Type} [CommRing A] [Algebra ℂ A] (x : Emb K → Aˣ) :
    vanishingIdeal (identityComponent K) ≤ RingHom.ker (eval x) ↔
    ∀ n ∈ rowLattice (allRows K), character x n = 1 := by
  rw [component_ideal,equations,Ideal.span_le]
  constructor
  · intro h n hn
    have he := RingHom.mem_ker.mp (h (show mon n - 1 ∈
      {f | ∃ m ∈ rowLattice (allRows K), f = mon m - 1} from ⟨n,hn,rfl⟩))
    rw [map_sub,map_one,eval_mon,sub_eq_zero] at he
    exact Units.ext he
  · intro h
    rintro _ ⟨n,hn,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,map_one,eval_mon,h n hn,Units.val_one,sub_self]

/-- The finite tensor evaluated at an idèle, as a complex Laurent algebra point. -/
def atBlock (u : IdeleGroup K) (v : Place ℚ) : Laurent K →+* Local v ℂ := by
  letI : Algebra ℂ (Local v ℂ) := Algebra.TensorProduct.rightAlgebra
  exact (eval (fun i : Emb K => atEmbedding v i (component K v u))).toRingHom

/-- The compact points of the unit torus have exactly the finite components
which satisfy the actual vanishing ideal of the connected Zariski closure. -/
theorem unitTorus_iff {u : IdeleGroup K} : u ∈ unitTorus K ↔
    u.1 = 1 ∧ u ∈ IdeleGroup.integralAtFinitePlaces ∧
      ∀ v, vanishingIdeal (identityComponent K) ≤ RingHom.ker (atBlock u v) := by
  have he (v : Place ℚ) : vanishingIdeal (identityComponent K) ≤ RingHom.ker (atBlock u v) ↔
      ∀ n ∈ rowLattice (allRows K), weightNorm n v u = 1 := by
    let : Algebra ℂ (Local v ℂ) := Algebra.TensorProduct.rightAlgebra
    exact factors_component_iff (fun i : Emb K => atEmbedding v i (component K v u))
  simp_rw [he]
  exact ⟨fun h => ⟨h.2,h.1.1,fun v _ hn => localKernel_weight h.1 hn v⟩,
    fun h => ⟨⟨h.2.1,fun _ hB v => h.2.2 v _ (indicator_mem_rowLattice hB)⟩,h.1⟩⟩

#print axioms component_eq
#print axioms component_ideal
#print axioms unitTorus_iff
end TorsionFields.Geometry.UnitSpectrum
