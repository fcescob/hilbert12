import Universal.ExactLevels
import Universal.PeriodFields
import Universal.FixedField

/-! Each block mean cuts out exactly the cyclic extension of its phase.
In particular the kernel description of the effective level field is the
compositum with K(i) of these individual cyclic fields. -/
noncomputable section
namespace TorsionFields
open IntermediateField Ground Finset Complex
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
  {k : ℕ} (p : Block k)

include hx in
lemma period_abelian_values :
    (∀ a, p.R (algebraMap K ℂ x) 1 a ∈ KAb K) ∧ p.C (algebraMap K ℂ x) 1 ∈ KAb K := by
  have := period_finite x hx p
  have := period_abelian x hx p
  have h a := abelian_le_KAb (periodField x p) (R_mem_period x p a)
  exact ⟨h,(KAb K).div_mem ((KAb K).sum_mem fun a _ => h a) ((KAb K).natCast_mem _)⟩

include hx in
theorem Block.fixes_C (σ : Gal(ℂ/K)) :
    σ (p.C (algebraMap K ℂ x) 1) = p.C (algebraMap K ℂ x) 1 ↔
    p.phase (algebraMap K ℂ x) σ.toRingEquiv = 1 := by
  let π := shift x hx p
  let _ := Fintype.ofFinite π.range
  let t : π.range →* ℂ := (Units.coeHom ℂ).comp
    ((rootsOfUnity p.m ℂ).subtype.comp π.range.subtype)
  let χ (a : ZMod p.m) := t ^ a.val
  let c (a : ZMod p.m) := p.R (algebraMap K ℂ x) 1 a / (p.m : ℂ)
  let f (g : π.range) := ∑ a, c a * χ a g
  have hc (a) : 0 < (c a).re + (c a).im := by
    have hm : 0 < (p.m:ℝ) := by exact_mod_cast NeZero.pos p.m
    unfold c
    rw [← ofReal_natCast,div_ofReal_re,div_ofReal_im,← add_div]
    exact div_pos (p.R_pos hx a) hm
  have he (g : Gal(ℂ/K)) : g (p.C (algebraMap K ℂ x) 1) = 0 + f (π.rangeRestrict g) := by
    rw [p.map_C x hx,zero_add,sum_div]
    refine sum_congr rfl fun a _ => ?_
    change _ = _ / _ * (t ^ a.val) _
    rw [MonoidHom.pow_apply,div_mul_eq_mul_div,mul_comm]
    rfl
  refine (fix_iff_translation (MonoidHom.id _) π.rangeRestrict π.rangeRestrict_surjective
    _ 0 f he σ).trans ?_
  rw [Hilbert12.stabilizer_expansion (χ := χ) (c := c) (fun _ => rfl) hc]
  change (∀ a : ZMod p.m, (t ^ a.val) (π.rangeRestrict σ) = 1) ↔ t (π.rangeRestrict σ) = 1
  constructor
  · intro h
    simpa only [ZMod.val_one'' (show p.m ≠ 1 from ne_of_gt p.lo),pow_one] using h 1
  · intro h a
    rw [MonoidHom.pow_apply,h,one_pow]

include hx in
theorem Block.cyclic_C :
    let L := K⟮p.C (algebraMap K ℂ x) 1⟯
    FiniteDimensional K L ∧ IsAbelianGalois K L ∧ IsCyclic Gal(L/K) := by
  let z := p.C (algebraMap K ℂ x) 1
  let L := K⟮z⟯
  have hz := (period_abelian_values x hx p).2
  obtain ⟨hfin,hab⟩ := finite_abelian_of_complex_commute (abelian_algebraic (mem_KAb.mp hz))
    (commute_of_mem_abelian _ hz)
  refine ⟨hfin,hab,?_⟩
  let ρ := (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K))
  have hρ := complex_restrict_surjective L
  have he : ρ.ker = (shift x hx p).ker := by
    ext σ
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change σ.restrictNormal L = 1 ↔ shift x hx p σ = 1
    rw [AlgEquiv.restrictNormal_eq_one_iff]
    refine ⟨fun h => rootsOfUnity.coe_injective ((p.fixes_C x hx σ).mp
      (h _ (mem_adjoin_simple_self K z))),fun h => ?_⟩
    refine equal_on_adjoin (S := {z}) (σ := σ) (τ := 1) ?_
    rintro _ rfl
    exact (p.fixes_C x hx σ).mpr (congrArg (fun u => u.val.val) h)
  let g := ρ.liftOfSurjective hρ ⟨shift x hx p,he.le⟩
  apply isCyclic_of_injective g
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨σ,rfl⟩ := hρ a
  have hg : g (ρ σ) = shift x hx p σ := MonoidHom.liftOfRightInverse_comp_apply ..
  exact MonoidHom.mem_ker.mp (show σ ∈ ρ.ker by rw [he]; exact hg.symm.trans ha)

def periodGenerators (n : ℕ) : Set ℂ :=
  insert I {z | ∃ k ≤ n, ∃ p : Block k, p.C (algebraMap K ℂ x) 1 = z}

theorem level_compositum (n : ℕ) :
    levelField x hx n = adjoin K (periodGenerators x n) := by
  have ha : adjoin K (periodGenerators x n) ≤ algebraicClosure K ℂ := by
    apply adjoin_le_iff.mpr
    rintro _ (rfl | ⟨k,_,p,rfl⟩)
    · exact mem_algebraicClosure_iff.mpr (isAlgebraic_iff_isIntegral.mpr
        (IsIntegral.of_pow (by decide : 0 < 2) (by rw [I_sq]; exact isIntegral_one.neg)))
    · exact mem_algebraicClosure_iff.mpr (abelian_algebraic
        (mem_KAb.mp (period_abelian_values x hx p).2))
  rw [levelField,eq_algebraic_fixed ha]
  congr 2
  ext σ
  rw [mem_levelKernel,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨he,hp⟩
    refine equal_on_adjoin (σ := σ) (τ := 1) (S := periodGenerators x n) ?_
    rintro _ (rfl | ⟨k,hk,p,rfl⟩)
    · change σ.toRingEquiv I = I
      rw [map_I,he,one_mul]
    · exact (p.fixes_C x hx σ).mpr (hp k hk p)
  · intro h
    refine ⟨?_,fun k hk p => (p.fixes_C x hx σ).mp (h _ (subset_adjoin K _ (.inr ⟨k,hk,p,rfl⟩)))⟩
    have he : σ.toRingEquiv I = I := h _ (subset_adjoin K _ (Set.mem_insert _ _))
    rw [eps,he,div_self I_ne_zero]

end TorsionFields
