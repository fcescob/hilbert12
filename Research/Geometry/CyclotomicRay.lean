import Research.Geometry.CyclotomicNorm
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicRayNorm

noncomputable section
namespace TorsionFields.Geometry
open RayClass GlobalClassFieldTheory.Reciprocity
open scoped Classical NumberField IsMulCommutative

private lemma ray_factor (a : IdeleGroup ℚ) (n : ℕ)
    (h : QuotientGroup.mk' (IdeleGroup.principalSubgroup ℚ) a ∈
      (rationalModulus n).congruenceSubgroup) :
    ∃ q : ℚˣ, a / IdeleGroup.principalIdele ℚ q ∈
      (rationalModulus n).ideleCongruenceSubgroup := by
  rw [RayClass.Modulus.congruenceSubgroup, ← Subgroup.mem_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_assoc, sup_idem, Subgroup.mem_sup] at h
  obtain ⟨u, hu, _, ⟨q,rfl⟩, rfl⟩ := h
  exact ⟨q, by rwa [mul_div_cancel_right]⟩

private lemma ray_integral {a : IdeleGroup ℚ} {n : ℕ}
    (h : a ∈ (rationalModulus n).ideleCongruenceSubgroup) :
    a ∈ IdeleGroup.integralAtFinitePlaces ∧ a.1 ∈ narrowInfiniteCongruenceSubgroup := by
  rw [rationalModulus, RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at h
  refine ⟨(FiniteIdeleGroup.mem_integralSubgroup_iff a.2).mpr fun v => ?_, h.1⟩
  exact localHigherUnitGroup_le_integralUnits v _
    ((mem_finiteCongruenceSubgroup_iff _ _).mp h.2 v)

/-- The archimedean sign fixes the ambiguity in the generator of the rational ideal. -/
private lemma ray_factor_unique {a : IdeleGroup ℚ} {m n : ℕ} {q r : ℚˣ}
    (hq : a / IdeleGroup.principalIdele ℚ q ∈ (rationalModulus m).ideleCongruenceSubgroup)
    (hr : a / IdeleGroup.principalIdele ℚ r ∈ (rationalModulus n).ideleCongruenceSubgroup) :
    q = r := by
  have he : a / IdeleGroup.principalIdele ℚ r / (a / IdeleGroup.principalIdele ℚ q) =
      IdeleGroup.principalIdele ℚ (q / r) := by rw [map_div, div_div_div_cancel_left]
  have hu := IdeleGroup.integralAtFinitePlaces.div_mem (ray_integral hr).1 (ray_integral hq).1
  have hp := narrowInfiniteCongruenceSubgroup.div_mem (ray_integral hr).2 (ray_integral hq).2
  rw [he, ← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker,
    IdeleGroup.fractionalIdeal_principalIdele] at hu
  rw [← Prod.fst_div, he, principalIdele_infinite_mem_iff_pos] at hp
  apply div_eq_one.mp
  apply Units.ext
  apply eq_of_spanSingleton_eq_of_pos hp zero_lt_one
  simpa only [coe_toPrincipalIdeal, Units.val_one, FractionalIdeal.spanSingleton_one] using
    congrArg Units.val hu

private lemma finitePrincipal_of_all_rays (a : IdeleGroup ℚ)
    (h : ∀ n : ℕ, n ≠ 0 → QuotientGroup.mk' (IdeleGroup.principalSubgroup ℚ) a ∈
      (rationalModulus n).congruenceSubgroup) : FinitePrincipal a := by
  obtain ⟨q,hq⟩ := ray_factor a 1 (h 1 one_ne_zero)
  let b := a / IdeleGroup.principalIdele ℚ q
  have hb (n : ℕ) (hn : n ≠ 0) : b ∈ (rationalModulus n).ideleCongruenceSubgroup := by
    obtain ⟨r, hr⟩ := ray_factor a n (h n hn)
    rwa [ray_factor_unique hr hq] at hr
  refine ⟨q, div_eq_one.mp ?_⟩
  change b.2 = 1
  apply RestrictedProduct.ext
  intro v
  change b.2 v = 1
  by_contra hv
  obtain ⟨k,hk⟩ := exists_localHigherUnitGroup_subset v
    (U := {b.2 v}ᶜ) (isOpen_compl_singleton.mem_nhds (Ne.symm hv))
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
  have hm := (mem_finiteCongruenceSubgroup_iff _ _).mp (hb (p ^ k) (pow_ne_zero _ hp.ne_zero)).2 v
  rw [rationalModulus_finitePart_apply, hp.factorization_pow, Finsupp.single_eq_same] at hm
  exact hk hm rfl

variable (n : ℕ) [NeZero n]

local instance cyclotomicRat : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

local instance cyclotomicRatAbelian : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {n} ℚ _

/-- The finite rational Artin symbol at level `n` (before the inversion in `recK`). -/
def rationalCyclo : IdeleGroup ℚ →* Gal(CyclotomicField n ℚ/ℚ) :=
  globalArtinMonoidHom (K := ℚ) (L := CyclotomicField n ℚ)

def FixesRoots (a : IdeleGroup ℚ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (z : CyclotomicField m ℚ), z ^ m = 1 → rationalCyclo m a z = z

private lemma fixed_level {a : IdeleGroup ℚ} (h : FixesRoots a) : rationalCyclo n a = 1 := by
  have ht : Algebra.adjoin ℚ {z : CyclotomicField n ℚ | ∃ i ∈ ({n} : Set ℕ),
      i ≠ 0 ∧ z ^ i = 1} = ⊤ :=
    top_unique fun z _ => IsCyclotomicExtension.adjoin_roots z
  suffices (rationalCyclo n a).toAlgHom = AlgHom.id ℚ (CyclotomicField n ℚ) from
    AlgEquiv.ext fun z => DFunLike.congr_fun this z
  apply AlgHom.ext_of_adjoin_eq_top ht
  rintro z ⟨i, hi, _, hz⟩
  change i = n at hi
  subst i
  exact h n z hz

/-- The simultaneous kernel at all cyclotomic levels is principal at the finite places. -/
theorem FixesRoots.finitePrincipal {a : IdeleGroup ℚ} (h : FixesRoots a) : FinitePrincipal a := by
  apply finitePrincipal_of_all_rays
  intro m hm
  let : NeZero m := ⟨hm⟩
  rw [← rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup m hm,
    ← globalIdeleClassArtinMonoidHom_eq_one_iff, globalIdeleClassArtinMonoidHom_mk]
  exact fixed_level m h

#print axioms FixesRoots.finitePrincipal
end TorsionFields.Geometry
