import Research.Geometry.Comparison
import Mathlib.RingTheory.DedekindDomain.Factorization

noncomputable section
namespace TorsionFields.Geometry
open NumberField Filter IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField K] [NumberField L] in
/-- A finite exceptional set upstairs excludes only finitely many places downstairs. -/
theorem eventually_all_above [Algebra K L] {p : Place L → Prop}
    (hp : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Place L, w.asIdeal.LiesOver v.asIdeal → p w := by
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp hp).image (HeightOneSpectrum.under (𝓞 K))).subset ?_
  intro v hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  obtain ⟨hover, hbad⟩ := not_imp.mp hw
  exact ⟨w, hbad, HeightOneSpectrum.ext (Ideal.LiesOver.over (P := w.asIdeal)
    (p := v.asIdeal)).symm⟩

namespace PlaceLocal

abbrev Local (w : Place L) := Localization.AtPrime w.asIdeal
abbrev Residue (w : Place L) := 𝓞 L ⧸ w.asIdeal

variable (w : Place L)

/-- The generic point of the local scheme. -/
def incl : Local w →+* L :=
  IsLocalization.lift (M := w.asIdeal.primeCompl) (g := algebraMap (𝓞 L) L)
    fun y => isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (w.asIdeal.primeCompl_le_nonZeroDivisors y.property))

lemma incl_algebraMap (a : 𝓞 L) :
    incl w (algebraMap (𝓞 L) (Local w) a) = algebraMap (𝓞 L) L a :=
  IsLocalization.lift_eq _ _

lemma incl_injective : Function.Injective (incl w) := by
  unfold incl
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  rw [(IsLocalization.injective (Local w) w.asIdeal.primeCompl_le_nonZeroDivisors).eq_iff,
    (IsFractionRing.injective (𝓞 L) L).eq_iff]

/-- Reduction to the actual quotient of the ring of integers at `w`. -/
def red : Local w →+* Residue w := by
  letI := Ideal.Quotient.field w.asIdeal
  exact IsLocalization.lift (M := w.asIdeal.primeCompl) (g := Ideal.Quotient.mk w.asIdeal)
    fun y => isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp y.property)

lemma red_algebraMap (a : 𝓞 L) :
    red w (algebraMap (𝓞 L) (Local w) a) = Ideal.Quotient.mk w.asIdeal a :=
  IsLocalization.lift_eq _ _

lemma red_surjective : Function.Surjective (red w) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨_, red_algebraMap w a⟩

variable {w}

lemma eventually_avoid (a : 𝓞 L) (ha : a ≠ 0) :
    ∀ᶠ w : Place L in cofinite, a ∉ w.asIdeal := by
  have h : Ideal.span {a} ≠ 0 := by rwa [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
  apply eventually_cofinite.mpr
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (not_not.mp hw))

lemma eventually_integral (x : L) : ∀ᶠ w : Place L in cofinite, x ∈ (incl w).range := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 L)⁰ x
  change x * algebraMap (𝓞 L) L b.val = algebraMap (𝓞 L) L a at hab
  filter_upwards [eventually_avoid b.val (nonZeroDivisors.ne_zero b.property)] with w hw
  let d : w.asIdeal.primeCompl := ⟨b.val, hw⟩
  refine ⟨IsLocalization.mk' (Local w) a d, ?_⟩
  apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := L) b.property)
  rw [hab, ← incl_algebraMap w, ← incl_algebraMap w a, ← map_mul,
    IsLocalization.mk'_spec (Local w) a d]

/-- A nonzero scalar cannot reduce to zero at infinitely many places, regardless of
which local representative is used. -/
lemma eventually_nonzero (x : L) (hx : x ≠ 0) :
    ∀ᶠ w : Place L in cofinite, ∀ z : Local w, incl w z = x → red w z ≠ 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 L)⁰ x
  change x * algebraMap (𝓞 L) L b.val = algebraMap (𝓞 L) L a at hab
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hab
    exact mul_ne_zero hx (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property) hab
  filter_upwards [eventually_avoid a ha] with w hw z hz hzero
  have he : z * algebraMap (𝓞 L) (Local w) b.val = algebraMap (𝓞 L) (Local w) a := by
    apply incl_injective w
    rw [map_mul, hz, incl_algebraMap, incl_algebraMap, hab]
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← red_algebraMap, ← he, map_mul, hzero, zero_mul]

/-- Reduction detects equality between two fixed homomorphisms outside a finite set. -/
lemma eventually_detect {B : Type} [CommRing B] (f g : B →+* L) :
    ∀ᶠ w : Place L in cofinite, ∀ s t : B →+* Local w,
      (incl w).comp s = f → (incl w).comp t = g → (red w).comp s = (red w).comp t →
        f = g := by
  by_cases h : f = g
  · exact .of_forall fun _ _ _ _ _ _ => h
  obtain ⟨a, ha⟩ := not_forall.mp (mt RingHom.ext_iff.mpr h)
  filter_upwards [eventually_nonzero (f a - g a) (sub_ne_zero.mpr ha)] with w hw s t hs ht he
  exfalso
  apply hw (s a - t a)
  · rw [map_sub, ← RingHom.comp_apply, ← RingHom.comp_apply (incl w) t, hs, ht]
  · rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun he a

variable [Algebra K L]

/-- The structure homomorphism of the localized integers over `𝓞 K`. -/
def base (K : Type) [Field K] [NumberField K] [Algebra K L] (w : Place L) : 𝓞 K →+* Local w :=
  (algebraMap (𝓞 L) (Local w)).comp (algebraMap (𝓞 K) (𝓞 L))

lemma incl_base (w : Place L) (a : 𝓞 K) :
    incl w (base K w a) = algebraMap K L (algebraMap (𝓞 K) K a) :=
  incl_algebraMap w (algebraMap (𝓞 K) (𝓞 L) a)

private lemma factor {B : Type} [CommRing B] (f : B →+* L)
    (h : ∀ a, f a ∈ (incl w).range) : ∃ s : B →+* Local w, (incl w).comp s = f := by
  let e := RingEquiv.ofBijective (incl w).rangeRestrict
    ⟨fun _ _ he => incl_injective w (congrArg Subtype.val he), (incl w).rangeRestrict_surjective⟩
  let t := f.codRestrict (incl w).range h
  exact ⟨e.symm.toRingHom.comp t, RingHom.ext fun a =>
    congrArg Subtype.val (e.apply_symm_apply (t a))⟩

/-- Finite type is enough for simultaneous integrality of all values in one chart. -/
lemma eventually_lift {B : Type} [CommRing B] (i : 𝓞 K →+* B) (hi : i.FiniteType)
    (f : B →+* L) (hf : f.comp i = (algebraMap K L).comp (algebraMap (𝓞 K) K)) :
    ∀ᶠ w : Place L in cofinite, ∃ s : B →+* Local w,
      (incl w).comp s = f ∧ s.comp i = base K w := by
  let := i.toAlgebra
  have : Algebra.FiniteType (𝓞 K) B := hi
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := 𝓞 K) (A := B)
  have he : ∀ᶠ w : Place L in cofinite, ∀ a ∈ (↑t : Set B), f a ∈ (incl w).range :=
    (eventually_all_finite t.finite_toSet).mpr fun a _ => eventually_integral (f a)
  filter_upwards [he] with w hw
  have h : ∀ a, f a ∈ (incl w).range := by
    intro a
    have ha : a ∈ Algebra.adjoin (𝓞 K) (↑t : Set B) := by rw [ht]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hw a ha
    | algebraMap r =>
      exact ⟨base K w r, (incl_base w r).trans (RingHom.congr_fun hf r).symm⟩
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  obtain ⟨s, hs⟩ := factor f h
  refine ⟨s, hs, RingHom.ext fun a => incl_injective w ?_⟩
  exact (RingHom.congr_fun hs (i a)).trans ((RingHom.congr_fun hf a).trans (incl_base w a).symm)

/-- An arithmetic Frobenius congruence gives a commuting diagram on the local ring,
its fraction field, and its residue field. -/
lemma frobenius_diagram {v : Place K} {σ : Gal(L/K)} (h : FrobAt v w σ) :
    ∃ (τ : Local w →+* Local w) (F : Residue w →+* Residue w),
      (incl w).comp τ = σ.toAlgHom.toRingHom.comp (incl w) ∧
      (red w).comp τ = F.comp (red w) ∧ (∀ x, F x = x ^ norm v) ∧
      v.asIdeal ≤ RingHom.ker ((red w).comp (base K w)) := by
  let u := MulSemiringAction.toRingHom (Gal(L/K)) (𝓞 L) σ
  let q := Ideal.Quotient.mk w.asIdeal
  have hu (z : 𝓞 L) : q (u z) = q z ^ norm v := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (h.2 z)
  have hm : w.asIdeal.primeCompl ≤ w.asIdeal.primeCompl.comap u := by
    intro z hz
    rw [Submonoid.mem_comap, Ideal.mem_primeCompl_iff, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (hu z).symm ▸ pow_ne_zero _ (mt Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hk : ∀ z ∈ w.asIdeal, (q.comp u) z = 0 := by
    intro z hz
    have hn : 0 < norm v := Nat.card_pos
    exact (hu z).trans (by rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      zero_pow hn.ne'])
  let τ : Local w →+* Local w := IsLocalization.map (Local w) u hm
  let F : Residue w →+* Residue w := Ideal.Quotient.lift w.asIdeal (q.comp u) hk
  have ht (z : 𝓞 L) : τ (algebraMap (𝓞 L) (Local w) z) = algebraMap (𝓞 L) (Local w) (u z) :=
    IsLocalization.map_eq hm z
  have hF (z : 𝓞 L) : F (q z) = q (u z) := Ideal.Quotient.lift_mk _ _ _
  refine ⟨τ, F, ?_, ?_, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, ht, incl_algebraMap]
    rfl
  · apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, ht, red_algebraMap]
    exact (hF z).symm
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hF z).trans (hu z)
  · intro x hx
    have := h.1
    rw [RingHom.mem_ker, RingHom.comp_apply, base, RingHom.comp_apply, red_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_of_liesOver w.asIdeal v.asIdeal x).mp hx

end PlaceLocal
end TorsionFields.Geometry
