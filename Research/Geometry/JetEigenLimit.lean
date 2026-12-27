import Research.Geometry.Tangent
import Research.Geometry.CompletedDomain
import Research.Geometry.CompletedPrime

/-! From generic first jets on the local model to actual tangent eigenvalues.
The linear coefficient need not be integral on the model: one denominator
works on the entire first thickening, even after rescaling the vector. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open Filter IsLocalRing TrivSqZeroExt Rigidity.InverseSpectrum
open scoped nonZeroDivisors Topology

variable {R : Type} [CommRing R] {z : PrimeSpectrum R}
  {ι : Type*} {l : Filter ι} {u : ι → R →+* R}

section Algebra
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] [IsFractionRing O F]
  (e : R →+* O) (hz : z.asIdeal = RingHom.ker e) (t : R →+* DualNumber F)
  (hred : (Dual.reduce F).comp t = (algebraMap O F).comp e)

/-- The dual-number evaluation kills the *saturation* of the square of the
section ideal, since away from the section it takes values in units. -/
theorem genericJetIdeal_two_le_ker (hz : z.asIdeal = RingHom.ker e)
    (hred : (Dual.reduce F).comp t = (algebraMap O F).comp e) :
    genericJetIdeal z 2 ≤ RingHom.ker t := by
  have hfst (a : R) : (t a).fst = 0 ↔ a ∈ z.asIdeal := by
    have h : (t a).fst = algebraMap O F (e a) := DFunLike.congr_fun hred a
    rw [h, hz, RingHom.mem_ker, map_eq_zero_iff _ (IsFractionRing.injective O F)]
  have hs : z.asIdeal ^ 2 ≤ RingHom.ker t := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, map_mul]
    apply TrivSqZeroExt.ext <;> simp [(hfst a).mpr ha, (hfst b).mpr hb]
  intro x hx
  obtain ⟨s, hs', hsx⟩ := (mem_genericJetIdeal_iff_exists z 2 x).mp hx
  have hu : IsUnit (t s) := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
    (fun h => hs' ((hfst s).mp h)))
  rw [RingHom.mem_ker, ← hu.mul_right_eq_zero, ← map_mul]
  exact hs hsx

variable [Algebra O R] (he : e.comp (algebraMap O R) = RingHom.id O)
  (ht : t.comp (algebraMap O R) = (Dual.base F).comp (algebraMap O F))

include he hz in
lemma finite_section_quotient : Module.Finite O (R ⧸ z.asIdeal) := by
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_surjective
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨e a, ?_⟩
  rw [IsScalarTower.algebraMap_apply O R, Ideal.Quotient.algebraMap_eq]
  apply Ideal.Quotient.eq.mpr
  rw [hz, RingHom.sub_mem_ker_iff]
  exact DFunLike.congr_fun he (e a)

omit [IsFractionRing O F] in
include ht in
private lemma dual_snd_scalar (r : O) (a : R) :
    (t (algebraMap O R r * a)).snd = algebraMap O F r * (t a).snd := by
  have h : t (algebraMap O R r) = inl (algebraMap O F r) := DFunLike.congr_fun ht r
  rw [map_mul, h, DualNumber.snd_mul]
  simp

variable [IsNoetherianRing R]
include he hz ht hred

/-- Clearing denominators on the finite first thickening. The scalar `c`
allows us to normalize the value of the vector on any chosen function. -/
theorem dual_denominator (c : F) : ∃ δ ∈ O⁰, ∀ a : R, ∃ y : O,
    algebraMap O F y = algebraMap O F δ * (c * (t a).snd) := by
  let I := z.asIdeal ^ 2
  have : Module.Finite O (R ⧸ I) := finite_quotient_pow _ (finite_section_quotient e hz he) 2
  have hI : I ≤ RingHom.ker t := (pow_le_genericJetIdeal z 2).trans
    (genericJetIdeal_two_le_ker e t hz hred)
  let t' := Ideal.Quotient.lift I t (fun _ ha => RingHom.mem_ker.mp (hI ha))
  let d : (R ⧸ I) →ₗ[O] F :=
    { toFun := fun x => c * (t' x).snd
      map_add' := fun x y => by rw [map_add, snd_add, mul_add]
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h : Ideal.Quotient.mk I (r • a) = r • Ideal.Quotient.mk I a :=
          map_smul (Ideal.Quotient.mkₐ O I) r a
        rw [← h]
        change c * (t (r • a)).snd = r • (c * (t a).snd)
        rw [Algebra.smul_def, dual_snd_scalar t ht, Algebra.smul_def, mul_left_comm] }
  obtain ⟨δ, hδ, hd⟩ := FractionalIdeal.isFractional_of_fg (S := O⁰) (Submodule.fg_range d)
  refine ⟨δ, hδ, fun a => ?_⟩
  have h := hd (c * (t a).snd) ⟨Ideal.Quotient.mk I a, rfl⟩
  rw [Algebra.smul_def] at h
  exact h

variable [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing R]

omit ht hred [IsNoetherianRing R] in
/-- Comparison with the scalar-adic filtration for a split section. Unlike
the general finite-fiber comparison, this needs no finite residue field. -/
private lemma section_jet_precision {b : O} (hb : b ≠ 0) :
    ∃ k : ℕ, maximalIdeal R ^ k ≤ genericJetIdeal z 2 ⊔ Ideal.span {algebraMap O R b} := by
  have hs (x : O) : e (algebraMap O R x) = x := DFunLike.congr_fun he x
  have := IsLocalHom.of_surjective e (fun x => ⟨_, hs x⟩)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr hb) hπ
  have hle : maximalIdeal R ^ n ≤ z.asIdeal ⊔ Ideal.span {algebraMap O R b} := by
    intro x hx
    have hm := Ideal.mem_map_of_mem e hx
    rw [Ideal.map_pow] at hm
    have hm' := Ideal.pow_right_mono (map_maximalIdeal_le e) n hm
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, ← hn, Ideal.mem_span_singleton] at hm'
    refine Submodule.mem_sup.mpr ⟨x - algebraMap O R (e x), ?_, _, ?_, sub_add_cancel ..⟩
    · rw [hz, RingHom.sub_mem_ker_iff, hs]
    · exact Ideal.mem_span_singleton.mpr (map_dvd _ hm')
  refine ⟨n * (2 + 1), ?_⟩
  rw [pow_mul]
  exact (Ideal.pow_right_mono hle _).trans (Ideal.sup_pow_add_le_pow_sup_pow.trans
    (sup_le_sup (pow_le_genericJetIdeal z 2) (Ideal.pow_le_self one_ne_zero)))

/-- Uniform continuity of a rescaled derivative on the generic first jet,
expressed in the fraction field using arbitrary nonzero integral moduli. -/
theorem dual_jet_precision (c : F) {b : O} (hb : b ≠ 0) :
    ∃ k : ℕ, ∀ x ∈ genericJetIdeal z 2 ⊔ maximalIdeal R ^ k,
      ∃ y : O, c * (t x).snd = algebraMap O F b * algebraMap O F y := by
  obtain ⟨δ, hδ, hd⟩ := dual_denominator e hz t hred he ht c
  obtain ⟨k, hk⟩ := section_jet_precision e hz he (mul_ne_zero hb (nonZeroDivisors.ne_zero hδ))
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp (sup_le le_sup_left hk hx)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨y, hy⟩ := hd s
  have ha' := RingHom.mem_ker.mp (genericJetIdeal_two_le_ker e t hz hred ha)
  refine ⟨y, ?_⟩
  rw [map_add, ha', zero_add, dual_snd_scalar t ht, map_mul, hy]
  ring

/-- The eigenvalue tends to one in the DVR topology. In fact only order two
in `JetsTendstoId` is used. -/
theorem eigen_congruent_of_jets {θ : ι → F} (hne : ∃ a, (t a).snd ≠ 0)
    (hj : JetsTendstoId z l u)
    (hθ : ∀ᶠ i in l, t.comp (u i) = (Dual.change (RingHom.id F) (θ i)).comp t)
    (b : O) (hb : b ≠ 0) :
    ∀ᶠ i in l, ∃ y : O, θ i - 1 = algebraMap O F b * algebraMap O F y := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨k, hk⟩ := dual_jet_precision e hz t hred he ht (t a).snd⁻¹ hb
  filter_upwards [hj 2 k, hθ] with i hi hiθ
  obtain ⟨y, hy⟩ := hk _ (hi a)
  have h : t (u i a) = Dual.change (RingHom.id F) (θ i) (t a) := DFunLike.congr_fun hiθ a
  rw [map_sub, h, snd_sub, Dual.change_snd, RingHom.id_apply,
    mul_sub, mul_left_comm, inv_mul_cancel₀ ha, mul_one] at hy
  exact ⟨y, hy⟩
end Algebra

section Completion
open NumberField
variable {D : Type} [Field D] [NumberField D] (w : Place D)
local notation "F" => w.adicCompletion D
local notation "O" => (w.adicCompletionIntegers D : Type)

/-- Principal integral congruences imply convergence in the actual field
topology on the adic completion, not just in a formal quotient system. -/
theorem tendsto_of_integral_congruent {g : ι → F} {a : F}
    (h : ∀ b : O, b ≠ 0 → ∀ᶠ i in l, ∃ y : O,
      g i - a = algebraMap O F b * algebraMap O F y) : Tendsto g l (𝓝 a) := by
  let : NontriviallyNormedField F :=
    Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x, hx, hx'⟩ := NormedField.exists_norm_lt F (lt_min hε zero_lt_one)
  obtain ⟨hxε, hx1⟩ := lt_min_iff.mp hx'
  let b : O := ⟨x, mem_adicCompletionIntegers_of_norm_le_one w hx1.le⟩
  have hb : b ≠ 0 := fun h0 => (norm_pos_iff.mp hx) (congrArg Subtype.val h0)
  filter_upwards [h b hb] with i hi
  obtain ⟨y, hy⟩ := hi
  rw [dist_eq_norm, hy, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hx.le
    (norm_le_one_of_mem_adicCompletionIntegers w y.property)) hxε

variable [IsLocalRing R] [IsNoetherianRing R] [Algebra (w.adicCompletionIntegers D) R]

theorem tendsto_eigen_of_jets {θ : ι → F} (e : R →+* O)
    (he : e.comp (algebraMap O R) = RingHom.id O) (hz : z.asIdeal = RingHom.ker e)
    (t : R →+* DualNumber F)
    (ht : t.comp (algebraMap O R) = (Dual.base F).comp (algebraMap O F))
    (hred : (Dual.reduce F).comp t = (algebraMap O F).comp e)
    (hne : ∃ a, (t a).snd ≠ 0) (hj : JetsTendstoId z l u)
    (hθ : ∀ᶠ i in l, t.comp (u i) = (Dual.change (RingHom.id F) (θ i)).comp t) :
    Tendsto θ l (𝓝 1) :=
  tendsto_of_integral_congruent w (eigen_congruent_of_jets e hz t hred he ht hne hj hθ)
end Completion

#print axioms genericJetIdeal_two_le_ker
#print axioms dual_jet_precision
#print axioms eigen_congruent_of_jets
#print axioms tendsto_eigen_of_jets
end TorsionFields.Geometry.Disk
