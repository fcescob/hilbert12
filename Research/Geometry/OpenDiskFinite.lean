import Research.Geometry.OpenDisk
import Research.Geometry.DiskTransferBase
import Research.Geometry.JetEigenLimit
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RingHom.Flat

/-! Finite freeness of the return map, and density of each horizontal subtree. -/
noncomputable section
namespace TorsionFields.Geometry.OpenDisk
open IsLocalRing MvPowerSeries PrimeSpectrum Rigidity.InverseSpectrum
open scoped Classical

section Lifting
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {ι : Type*}

private lemma mem_principal_pi (r : A) (x : ι → M) :
    x ∈ Ideal.span {r} • (⊤ : Submodule A (ι → M)) ↔
      ∀ i, x i ∈ Ideal.span {r} • (⊤ : Submodule A M) := by
  simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

private lemma complete_pi (r : A) (ι : Type*) [IsAdicComplete (Ideal.span {r}) M] :
    IsAdicComplete (Ideal.span {r}) (ι → M) where
  haus' x hx := by
    simp only [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, mem_principal_pi] at hx
    ext i
    apply IsHausdorff.haus' (I := Ideal.span {r})
    simpa only [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow] using fun n ↦ hx n i
  prec' f hf := by
    simp only [SModEq.sub_mem, Ideal.span_singleton_pow, mem_principal_pi, Pi.sub_apply] at hf ⊢
    have h (i : ι) := IsPrecomplete.prec' (I := Ideal.span {r}) (fun n ↦ f n i) (by
      intro m n hmn
      simpa only [SModEq.sub_mem, Ideal.span_singleton_pow] using hf hmn i)
    choose y hy using h
    refine ⟨y, fun n i ↦ ?_⟩
    simpa only [SModEq.sub_mem, Ideal.span_singleton_pow] using hy i n

/-- A relation divisible by `r` can be divided by `r` again if the target has no
`r`-torsion. Thus a kernel trivial modulo `r` vanishes by separation. -/
private lemma injective_of_kernel (r : A) [IsHausdorff (Ideal.span {r}) M] (L : M →ₗ[A] N)
    (hr : ∀ y : N, r • y = 0 → y = 0)
    (hk : ∀ x, L x = 0 → x ∈ Ideal.span {r} • (⊤ : Submodule A M)) :
    Function.Injective L := by
  apply (injective_iff_map_eq_zero L).mpr
  intro x hx
  apply IsHausdorff.haus' (I := Ideal.span {r})
  simp only [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hk ⊢
  intro n
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y, rfl⟩ := hk x hx
    obtain ⟨z, rfl⟩ := ih y (hr _ (by rwa [map_smul] at hx))
    exact ⟨z, by rw [pow_succ', mul_smul]⟩

private lemma finite_flat_of_basis {B : Type*} [CommRing B] [Nontrivial B] [Fintype ι]
    (g : A →+* B) (v : ι → B)
    (h : Function.Bijective fun c : ι → A ↦ ∑ i, g (c i) * v i) :
    g.Finite ∧ g.Flat ∧ Function.Injective g := by
  let := g.toAlgebra
  have hb : Function.Bijective (Fintype.linearCombination A v) := by
    have e : ⇑(Fintype.linearCombination A v) = fun c : ι → A ↦ ∑ i, g (c i) * v i := by
      funext c
      simp only [Fintype.linearCombination_apply, Algebra.smul_def]
      rfl
    rwa [e]
  have : Module.Free A B := Module.Free.of_equiv (LinearEquiv.ofBijective _ hb)
  exact ⟨Module.Finite.of_surjective _ hb.2, Module.Flat.of_free, FaithfulSMul.algebraMap_injective A B⟩
end Lifting

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] {J : Type} [Fintype J] (D : OpenDisk p O J)

/-- On the residue field the chosen return power acts as the identity. -/
private lemma reduce_f (t : R O J) :
    (D.f t).map (residue O) = expand D.q (Nat.zero_lt_of_lt D.q_gt_one).ne' (t.map (residue O)) := by
  have hp := (Fact.out : p.Prime)
  have hchar : CharP (ResidueField O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue O), residue_eq_zero_iff, D.hp]
    exact Ideal.mem_span_singleton_self _
  have hf (u : R O J) : (D.f u).map (residue O) = (u.map (residue O)) ^ D.q := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (D.f_frob u)
    have h := congrArg (MvPowerSeries.map (residue O)) hw
    rw [map_sub, map_pow, map_mul, ← map_natCast (C (σ := J) (R := O)), MvPowerSeries.map_C,
      map_natCast, CharP.cast_eq_zero _ p, map_zero, zero_mul] at h
    exact sub_eq_zero.mp h
  have he : iterateFrobenius (ResidueField O) p D.a = RingHom.id _ := by
    ext1 x
    obtain ⟨r, rfl⟩ := residue_surjective x
    have h := congrArg constantCoeff (hf (C r))
    rw [D.f_scalar, MvPowerSeries.map_C, map_pow, constantCoeff_C] at h
    exact h.symm
  rw [hf]
  change (t.map (residue O)) ^ p ^ D.a = _
  rw [← map_iterateFrobenius_expand p hp.ne_zero, he, MvPowerSeries.map_id]
  rfl

private def exponent {q : ℕ} (i : J → Fin q) : J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (i j).val

private lemma split_exponent {q : ℕ} (hq : 0 < q) (d : J →₀ ℕ) :
    ∃ (i : J → Fin q) (n : J →₀ ℕ), d = q • n + exponent i := by
  refine ⟨fun j ↦ ⟨d j % q, Nat.mod_lt _ hq⟩, d.mapRange (· / q) (Nat.zero_div _), ?_⟩
  ext j
  change d j = q • (d j / q) + d j % q
  rw [smul_eq_mul, Nat.div_add_mod]

private lemma exponent_unique {q : ℕ} {i j : J → Fin q} {m n : J →₀ ℕ}
    (h : q • m + exponent i = q • n + exponent j) : i = j := by
  funext k
  apply Fin.ext
  have he : q * m k + (i k).val = q * n k + (j k).val := by
    simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using! DFunLike.congr_fun h k
  simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (i k).isLt, Nat.mod_eq_of_lt (j k).isLt] using
    congrArg (· % q) he

/-- The expected basis map, viewed first as a coefficient-linear map. -/
private def pack : ((J → Fin D.q) → R O J) →ₗ[O] R O J where
  toFun v := ∑ i, D.f (v i) * monomial (exponent i) 1
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul, map_mul,
      D.f_scalar, mul_assoc]

/-- Modulo `p` the basis map just interlaces the coefficients, according to their
multidegrees modulo `q`. -/
private lemma coeff_pack (v : (J → Fin D.q) → R O J) (i : J → Fin D.q) (n : J →₀ ℕ) :
    residue O (MvPowerSeries.coeff (D.q • n + exponent i) (D.pack v)) =
      residue O (MvPowerSeries.coeff n (v i)) := by
  rw [← MvPowerSeries.coeff_map]
  change MvPowerSeries.coeff _ (MvPowerSeries.map _ (∑ j, D.f (v j) * monomial (exponent j) 1)) = _
  simp only [map_sum, map_mul, D.reduce_f, MvPowerSeries.map_monomial, map_one]
  rw [Finset.sum_eq_single i]
  · rw [coeff_add_mul_monomial, coeff_expand_smul, MvPowerSeries.coeff_map, mul_one]
  · intro j _ hji
    rw [coeff_mul_monomial, mul_one]
    split_ifs with hle
    · by_contra hne
      obtain ⟨m, -, hm⟩ := support_expand_subset D.q (Nat.zero_lt_of_lt D.q_gt_one).ne'
        ((v j).map (residue O)) hne
      apply hji
      apply exponent_unique (m := m) (n := n)
      exact (congrArg (· + exponent j) hm).trans (tsub_add_cancel_of_le hle)
    · rfl
  · simp

include D in
private lemma mem_p_series (u : R O J) :
    u ∈ Ideal.span {(p : O)} • (⊤ : Submodule O (R O J)) ↔
      ∀ n, residue O (MvPowerSeries.coeff n u) = 0 := by
  refine (mem_principal_pi (p : O) (show (J →₀ ℕ) → O from u)).trans ?_
  simp only [smul_eq_mul, Ideal.mul_top, residue_eq_zero_iff, D.hp, MvPowerSeries.coeff_apply]

variable [IsAdicComplete (maximalIdeal O) O]

private lemma pack_bijective : Function.Bijective D.pack := by
  let P := Ideal.span {(p : O)}
  have : IsAdicComplete P O := by unfold P; rw [← D.hp]; infer_instance
  have : IsAdicComplete P (R O J) := complete_pi (M := O) (p : O) (J →₀ ℕ)
  have : IsAdicComplete P ((J → Fin D.q) → R O J) := complete_pi (M := R O J) (p : O) _
  constructor
  · apply injective_of_kernel (p : O) D.pack
    · intro y hy
      rw [smul_eq_C_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_left ((map_ne_zero_iff C C_injective).mpr
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    · intro v hv
      rw [mem_principal_pi]
      intro i
      apply (D.mem_p_series _).mpr
      intro n
      rw [← D.coeff_pack v i n, hv, map_zero, map_zero]
  · apply surjective_of_mkQ_comp_surjective (I := P)
    intro u
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ u
    let v : (J → Fin D.q) → R O J := fun i n ↦ MvPowerSeries.coeff (D.q • n + exponent i) y
    refine ⟨v, (Submodule.Quotient.eq _).mpr ((D.mem_p_series _).mpr ?_)⟩
    intro d
    obtain ⟨i, n, rfl⟩ := split_exponent (Nat.zero_lt_of_lt D.q_gt_one) d
    rw [map_sub, map_sub, D.coeff_pack, sub_eq_zero]
    rfl

private lemma f_properties : D.f.Finite ∧ D.f.Flat ∧ Function.Injective D.f :=
  finite_flat_of_basis D.f (fun i : J → Fin D.q ↦ monomial (exponent i) 1) D.pack_bijective

theorem f_finite : D.f.Finite := D.f_properties.1

theorem f_flat : D.f.Flat := D.f_properties.2.1

theorem f_injective : Function.Injective D.f := D.f_properties.2.2

variable {t : PrimeSpectrum (R O J)}

/-- Finiteness of the coordinate ring of every inverse point over the original DVR. -/
theorem finite_quotient (ht : t ∈ inverseOrbit D.f (origin O J)) :
    Module.Finite O (R O J ⧸ t.asIdeal) := by
  have : Module.Finite O (R O J ⧸ (origin O J).asIdeal) :=
    Disk.finite_section_quotient constantCoeff rfl (RingHom.ext fun x ↦ constantCoeff_C (σ := J) x)
  exact Disk.finite_quotient_of_mem_inverseOrbit O D.f_finite D.f_scalar ht

private lemma open_of_finite_flat {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {g : A →+* B} (hf : g.Finite) (hflat : g.Flat) : IsOpenMap (comap g) := by
  let := g.toAlgebra
  have : Module.Finite A B := hf
  have : Module.Flat A B := hflat
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) (S := B)

/-- A single inverse point suffices: the full subtree below that point is dense. -/
theorem descendant_density [Finite (ResidueField O)] (he : EtaleAt D.f (origin O J))
    (ht : t ∈ inverseOrbit D.f (origin O J)) : vanishingIdeal (inverseOrbit D.f t) = ⊥ := by
  have := NoZeroDivisors.to_isDomain (R O J)
  have : IsLocalHom (constantCoeff : R O J →+* O) := ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩
  have : Finite (ResidueField (R O J)) :=
    Finite.of_injective _ (ResidueField.map (constantCoeff : R O J →+* O)).injective
  refine frobenius_descendant_density_of_isOpenMap D.f_finite D.f_injective
    (open_of_finite_flat D.f_finite D.f_flat) ?_ (map_natCast D.f p) D.q_gt_one D.f_frob
    ?_ D.f_origin he ht
  · rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, map_natCast,
      ← mem_nonunits_iff, ← mem_maximalIdeal, D.hp]
    exact Ideal.mem_span_singleton_self _
  · change constantCoeff (p : R O J) ≠ 0
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

#print axioms f_finite
#print axioms f_flat
#print axioms f_injective
#print axioms finite_quotient
#print axioms descendant_density
end TorsionFields.Geometry.OpenDisk
