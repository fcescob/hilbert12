import Research.Geometry.Base
import Research.Geometry.LocalPowersProfinite
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlaceCompletionInstances
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuedTopology
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness

noncomputable section
namespace TorsionFields.Geometry.LocalPowers
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- The canonical valuation makes the completion a local field. In characteristic
zero the local power-class theorem applies to every positive exponent. -/
theorem finiteIndex_pow_adic (w : Place K) (hm : 0 < m) :
    (powMonoidHom (α := (w.adicCompletion K)ˣ) m).range.FiniteIndex := by
  let F := w.adicCompletion K
  let ν : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let : ValuativeRel F := ValuativeRel.ofValuation ν
  let : ν.Compatible := Valuation.Compatible.ofValuation ν
  let : IsNonarchimedeanLocalField F :=
    { toIsValuativeTopology := LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
        F (WithZero (Multiplicative ℤ))
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := (ValuativeRel.isNontrivial_iff_isNontrivial ν).mpr inferInstance }
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr
    (LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero F m (Nat.cast_ne_zero.mpr hm.ne'))

/-- The integral units are saturated in the field units: valuation one of an
`m`-th power forces valuation one of its root. -/
theorem finiteIndex_pow_integralUnits (w : Place K) (hm : 0 < m) :
    (powMonoidHom (α := (w.adicCompletionIntegers K).units) m).range.FiniteIndex := by
  let U := (w.adicCompletionIntegers K).units
  have := finiteIndex_pow_adic w hm
  apply Subgroup.finiteIndex_of_le (H := (powMonoidHom m).range.comap U.subtype)
  intro x hx
  obtain ⟨y, hy⟩ := hx
  change y ^ m = x.val at hy
  have hyU : y ∈ U := by
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one,
      ← pow_eq_one_iff_of_nonneg zero_le hm.ne', ← map_pow, ← Units.val_pow_eq_pow_val, hy]
    exact adicCompletionIntegers.mem_units_iff_valued_eq_one.mp x.property
  exact ⟨⟨y, hyU⟩, Subtype.ext hy⟩

private lemma integralUnits_totallyDisconnected (w : Place K) :
    TotallyDisconnectedSpace (w.adicCompletionIntegers K).units := by
  have : TotallyDisconnectedSpace (w.adicCompletion K)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  infer_instance

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]

/-- The image is automatically integral: all positive powers are bounded on
the compact source, and the same holds for the inverse. -/
lemma integral_of_compact (w : Place K) (f : G →* (w.adicCompletion K)ˣ)
    (hf : Continuous f) (x : G) : f x ∈ (w.adicCompletionIntegers K).units := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (Units.continuous_val.comp hf).norm.continuousOn
  have h (y : G) : (f y).val ∈ w.adicCompletionIntegers K := by
    have hb : ‖(f y).val‖ ≤ 1 := by
      by_contra! hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
      have hle : ‖(f (y ^ n)).val‖ ≤ C := hC ⟨y ^ n, Set.mem_univ _, rfl⟩
      rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hle
      exact hn.not_ge hle
    rw [mem_adicCompletionIntegers, ← map_one (Valued.v (R := w.adicCompletion K)),
      ← Valued.toNormedField.norm_le_iff, norm_one]
    exact hb
  have hinv := h x⁻¹
  rw [map_inv] at hinv
  exact ⟨h x, hinv⟩

/-- An arbitrary compact group embedded in a finite product of multiplicative
adic completions has finite power index. No openness or product decomposition
of the subgroup itself is needed. -/
theorem finiteIndex_pow_of_adicEmbedding {ι : Type*} [Finite ι] (w : ι → Place K)
    (f : G →* ∀ i, ((w i).adicCompletion K)ˣ) (hf : Continuous f)
    (hi : Function.Injective f) (hm : 0 < m) :
    (powMonoidHom (α := G) m).range.FiniteIndex := by
  let U := fun i => ((w i).adicCompletionIntegers K).units
  let g := fun i => (Pi.evalMonoidHom (fun j => ((w j).adicCompletion K)ˣ) i).comp f
  have hg (i : ι) : Continuous (g i) := (continuous_apply i).comp hf
  let F : G →* ∀ i, U i := MonoidHom.pi fun i =>
    (g i).codRestrict (U i) (integral_of_compact (w i) (g i) (hg i))
  have hF : Continuous F := continuous_pi fun i => (hg i).subtype_mk _
  have hFi : Function.Injective F := fun _ _ he => hi (funext fun i =>
    congrArg Subtype.val (congrFun he i))
  let : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.mp (isCompact_finiteLocalUnits K (w i))
  let : ∀ i, TotallyDisconnectedSpace (U i) := fun i => integralUnits_totallyDisconnected (w i)
  exact finiteIndex_pow_of_injective F hF hFi
    (finiteIndex_pow_pi (B := fun i => ↥(U i)) fun i => finiteIndex_pow_integralUnits (w i) hm)

/-- In particular, every compact subgroup of a single local multiplicative
group has finite quotient by its own `m`-th powers. -/
theorem finiteIndex_pow_of_isCompact_adic (w : Place K) (H : Subgroup (w.adicCompletion K)ˣ)
    (hH : IsCompact (H : Set (w.adicCompletion K)ˣ)) (hm : 0 < m) :
    (powMonoidHom (α := H) m).range.FiniteIndex := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  exact finiteIndex_pow_of_adicEmbedding (fun _ : Unit => w)
    (MonoidHom.pi fun _ => H.subtype) (continuous_pi fun _ => continuous_subtype_val)
    (fun _ _ h => Subtype.ext (congrFun h ())) hm

#print axioms finiteIndex_pow_of_adicEmbedding
#print axioms finiteIndex_pow_of_isCompact_adic
end TorsionFields.Geometry.LocalPowers
