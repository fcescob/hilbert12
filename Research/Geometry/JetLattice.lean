import Research.Geometry.Base
import Research.Geometry.CompletedDomain
import Research.Geometry.CompletedPrime
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Topology.Algebra.Module.Compact
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.LocallyCompact

/-! From coefficientwise convergence in a generic chart to integral jet
congruences. Each finite thickening is a finite module over a compact ring.
The images of the congruence submodules are therefore closed, even for
coordinates with denominators and with no topology chosen on the stalk. -/
namespace TorsionFields.Geometry.Disk
open Filter IsLocalRing MvPowerSeries Rigidity.InverseSpectrum
open scoped Topology

variable {R : Type*} [CommRing R] {ι J : Type*} {l : Filter ι}

section Compact
variable (O : Type*) [CommRing O] {F : Type*} [Field F] [Algebra O F]
  [TopologicalSpace F] [IsTopologicalRing F] (hc : IsCompact (Set.range (algebraMap O F)))
include hc

private lemma compact_coeff_module {B : Type*} {M : Submodule O (B → F)} (hM : M.FG) :
    IsCompact (M : Set (B → F)) := by
  let : TopologicalSpace O := TopologicalSpace.induced (algebraMap O F) inferInstance
  have hi : Topology.IsInducing (algebraMap O F) := ⟨rfl⟩
  have : CompactSpace O := by
    rw [← isCompact_univ_iff, hi.isCompact_iff, Set.image_univ]
    exact hc
  have : ContinuousSMul O F := by
    constructor
    simp only [Algebra.smul_def]
    exact (hi.continuous.comp continuous_fst).mul continuous_snd
  exact Submodule.isCompact_of_fg hM

variable [IsNoetherianRing O] [Algebra O R] [T2Space F]

/-- A linear family of coordinates with kernel `I` factoring through a finite
thickening `R/N` detects congruence modulo `I + H` for any finite quotient
`R/H`. No integral basis for the image or for its ambient space is needed. -/
theorem eventually_mem_of_tendsto_coords {B : Type*} (L : R →ₗ[O] (B → F))
    {N I H : Ideal R} (hN : Module.Finite O (R ⧸ N)) (hNI : N ≤ I)
    (hI : ∀ a, a ∈ I ↔ L a = 0) (hH : Finite (R ⧸ H))
    {x : ι → R} (hx : Tendsto (fun i => L (x i)) l (𝓝 0)) :
    ∀ᶠ i in l, x i ∈ I ⊔ H := by
  let V := Submodule.restrictScalars O N
  let W := Submodule.restrictScalars O H
  have hV : V ≤ LinearMap.ker L := fun a ha => (hI a).mp (hNI ha)
  have : Module.Finite O (R ⧸ V) := hN
  have hfg : (W.map L).FG := by
    rw [← V.liftQ_mkQ L hV, Submodule.map_comp]
    exact (IsNoetherian.noetherian _).map _
  have hclosed := (compact_coeff_module O hc hfg).isClosed
  by_contra hn
  have hb : ∃ᶠ i in l, ∃ q : R ⧸ H, Ideal.Quotient.mk H (x i) = q ∧ x i ∉ I ⊔ H :=
    (not_eventually.mp hn).mono fun _ hi => ⟨_, rfl, hi⟩
  obtain ⟨q, hq⟩ := frequently_exists.mp hb
  obtain ⟨k, hk, hk'⟩ := hq.exists
  have ht := hx.const_sub (L (x k))
  rw [sub_zero] at ht
  have hm : L (x k) ∈ W.map L := by
    apply hclosed.mem_of_frequently_of_tendsto _ ht
    exact hq.mono fun i hi => ⟨x k - x i, Ideal.Quotient.eq.mp (hk.trans hi.1.symm), map_sub L _ _⟩
  obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp hm
  apply hk'
  refine Submodule.mem_sup.mpr ⟨x k - a, (hI _).mpr ?_, a, ha, sub_add_cancel ..⟩
  rw [map_sub, he, sub_self]

variable [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
  {p : PrimeSpectrum R} [hp : Module.Finite O (R ⧸ p.asIdeal)] {u : ι → R →+* R}

/-- Coefficientwise convergence in a generic power series chart suffices for
the uniform integral jet topology. The index set of variables may be infinite. -/
theorem jetsTendstoId_of_coeff_of_compact (φ : R →+* MvPowerSeries J F)
    (hφ : φ.comp (algebraMap O R) = MvPowerSeries.C.comp (algebraMap O F))
    (hker : ∀ (j : ℕ) (a : R), a ∈ genericJetIdeal p j ↔
      ∀ d : J →₀ ℕ, d.degree < j → coeff d (φ a) = 0)
    (h : ∀ a d, Tendsto (fun i => coeff d (φ (u i a))) l (𝓝 (coeff d (φ a)))) :
    JetsTendstoId p l u := by
  apply jetsTendstoId_iff_pointwise.mpr
  intro j k a
  let B := {d : J →₀ ℕ // d.degree < j}
  let L : R →ₗ[O] (B → F) :=
    { toFun := fun x d => coeff d.val (φ x)
      map_add' := fun x y => by ext d; simp only [map_add, Pi.add_apply]
      map_smul' := fun r x => by
        have hs : φ (algebraMap O R r) = C (algebraMap O F r) := DFunLike.congr_fun hφ r
        ext d
        rw [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, map_mul, hs, coeff_C_mul,
          Algebra.smul_def] }
  have hL (x : R) : x ∈ genericJetIdeal p j ↔ L x = 0 := by
    rw [hker]
    exact ⟨fun hx => funext fun d => hx d.val d.property,
      fun hx d hd => congrFun hx ⟨d, hd⟩⟩
  refine eventually_mem_of_tendsto_coords O hc L (finite_quotient_pow _ hp j)
    (pow_le_genericJetIdeal p j) hL (finite_quotient_iff.mpr ⟨k, le_rfl⟩) ?_
  apply tendsto_pi_nhds.mpr
  intro d
  change Tendsto (fun i => coeff d.val (φ (u i a - a))) l (𝓝 0)
  simpa only [map_sub, sub_self] using (h a d.val).sub_const (coeff d.val (φ a))
end Compact

section Completion
open NumberField
variable {D : Type} [Field D] [NumberField D] (w : Place D)
  [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
  [Algebra (w.adicCompletionIntegers D) R] {p : PrimeSpectrum R}
  [Module.Finite (w.adicCompletionIntegers D) (R ⧸ p.asIdeal)] {u : ι → R →+* R}
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D

/-- At a finite place of a number field all compactness hypotheses are automatic. -/
theorem jetsTendstoId_of_coeff (φ : R →+* MvPowerSeries J F)
    (hφ : φ.comp (algebraMap O R) = MvPowerSeries.C.comp (algebraMap O F))
    (hker : ∀ (j : ℕ) (a : R), a ∈ genericJetIdeal p j ↔
      ∀ d : J →₀ ℕ, d.degree < j → coeff d (φ a) = 0)
    (h : ∀ a d, Tendsto (fun i => coeff d (φ (u i a))) l (𝓝 (coeff d (φ a)))) :
    JetsTendstoId p l u := by
  have : CompactSpace O := Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  exact jetsTendstoId_of_coeff_of_compact O (isCompact_range continuous_subtype_val) φ hφ hker h
end Completion

#print axioms eventually_mem_of_tendsto_coords
#print axioms jetsTendstoId_of_coeff_of_compact
#print axioms jetsTendstoId_of_coeff
end TorsionFields.Geometry.Disk
