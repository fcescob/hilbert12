import Universal.BudgetCut
import DivisionFrobenius.RayDecomp
import DivisionFrobenius.CFTTransfer

/-! Section 8. Transfer one primary component at a time. Only the exact powers
above two are included; the discarded factor at two is trivial. -/
noncomputable section
namespace TorsionFields.Budget
open Hilbert12 DivisionFrobenius DivisionFrobenius.Families DivisionFrobenius.Assembly
open DivisionFrobenius.Primary DivisionFrobenius.RayDecomp DivisionFrobenius.IdeleRay
open SignedRay.Effective
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {n p W : ℕ}
  {f : Modulus K} {hp : p ∈ (len n).primeFactors}

omit [Algebra K ℂ] in
lemma height_pos (f : Modulus K) (r : ℕ) : 0 < towerBound K r f.finite.absNorm :=
  towerBound_pos K r (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp f.finite_ne_bot))

private lemma primitive_in (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (n : ℕ) (d : DigitArray.Div (len n)) :
    ∃ ζ : En (K := K) n d, IsPrimitiveRoot ζ d.val := by
  let E := En (K := K) n d
  let z : E := ⟨zetaE n d,IntermediateField.mem_adjoin_simple_self _ _⟩
  exact ⟨z,IsPrimitiveRoot.of_map_of_injective (f := E.val) (CFT.zetaE_primitive n d) E.val.injective⟩

lemma len_le_R (n : ℕ) : len n ≤ R (n+1) := Nat.le_add_right _ _
lemma two_le_R (n : ℕ) : 2 ≤ R n := Nat.le_add_left _ _
lemma prime_slot_le (hp : p ∈ (len n).primeFactors) : (ordProjDiv hp).val ≤ R (n+1) :=
  (Nat.le_of_dvd (NeZero.pos _) (ordProjDiv hp).dvd).trans (len_le_R n)

/-- The arithmetic transfer theorem instantiated with our sharper support. -/
theorem bounded_primary (χ : RayClass f →* ℂˣ) (hχ : ∀ g, χ g ^ (n+1) = 1)
    (hp : p ∈ (len n).primeFactors) (hq : 2 < p ^ (len n).factorization p) :
    ∃ W, 0 < W ∧ W ≤ supportBound K (R (n+1)) f.finite.absNorm ∧ len n ∣ W ∧
      FiniteSupport (places K W) f ∧
      Nonempty (PrimaryRay n W (primaryComp (len n) p χ) p hp) := by
  obtain ⟨ζ,hζ⟩ := primitive_in K n (ordProjDiv hp)
  obtain ⟨W,hw,hW,hd,hf,hL,hF⟩ := ray_support f hζ (two_le_R _) (prime_slot_le hp)
  have hl := (Nat.dvd_factorial (NeZero.pos (len n)) (len_le_R n)).trans hd
  have hsup : FiniteSupport (places K W) f := fun v hv => (mem_places hw.ne' v).mpr (hf v hv)
  exact ⟨W,hw,hW,hl,hsup,primaryRay_of_support hw.ne' hl hsup χ hχ hp hq hL hF
    (above_places _ _ hw.ne') (away_places _ hw.ne' ((ordProjDiv hp).dvd.trans hl))⟩

variable {χp : RayClass f →* ℂˣ} (D : PrimaryRay n W χp p hp)
  (hw : 0 < W) (hW : W ≤ supportBound K (R (n+1)) f.finite.absNorm) (hl : len n ∣ W)

include hw hW hl in
lemma primary_eigen :
    SmallEigen (En (K := K) n (ordProjDiv hp)) (R (n+1)) (towerBound K (R (n+1)) f.finite.absNorm)
      (fun σ => (D.ψ (Ray.classOf D.mL σ) : ℂ)) := by
  obtain ⟨ζ,hζ⟩ := primitive_in K n (ordProjDiv hp)
  have hE := ray_cyclotomic_bounds K hζ (two_le_R _) (prime_slot_le hp)
  have hcut := bound_cut D.mL D.ψ (NeZero.pos (ordProjDiv hp).val) D.ψ_pow_apply
    (prime_slot_le hp) hw ((ordProjDiv hp).dvd.trans hl) D.hmL hW hE.1 hE.2
  exact smallEigen_of_ray D.mL D.ψ (n := (ordProjDiv hp).val) D.ψ_pow_apply
    (hζ.map_of_injective (algebraMap (En (K := K) n (ordProjDiv hp)) ℂ).injective)
    ⟨ζ,rfl⟩ (height_pos f _) hcut.1 hcut.2

include hw hW hl in
lemma primary_sign : ∃ (z : ℂ) (b : K), b ≠ 0 ∧ z^2 = algebraMap K ℂ b ∧
    IsIntegral ℤ z ∧ (∀ τ : RingAut ℂ, ‖τ z‖ ≤ (R (n+1):ℝ)*towerBound K (R (n+1)) f.finite.absNorm) ∧
    (p ≠ 2 → z = 1) ∧ ∀ σ : Gal(ℂ/K), (D.ε (Ray.classOf D.mE σ):ℂ) = σ z / z := by
  by_cases h : p = 2
  · have hK := ground_bound K (two_le_R (n+1))
    have hcut := bound_cut D.mE D.ε two_pos D.ε_sq_apply (two_le_R _) hw
      ((dvd_mul_right 2 (n+1)).trans hl) D.hmE hW hK.1 hK.2
    obtain ⟨z,b,hb,hz,hi,ho,he⟩ := quadraticEigen_of_ray D.mE D.ε D.ε_sq_apply
      (height_pos f _) hcut.1 hcut.2
    exact ⟨z,b,hb,hz,hi,ho,fun h' => (h' h).elim,he⟩
  · refine ⟨1,1,one_ne_zero,by simp,isIntegral_one,?_,fun _ => rfl,?_⟩
    · intro τ
      rw [map_one,norm_one]
      exact_mod_cast (show 1 ≤ R (n+1) * towerBound K (R (n+1)) f.finite.absNorm from
        Nat.mul_pos (lt_of_lt_of_le two_pos (two_le_R _)) (height_pos f _))
    · intro σ
      rw [D.ε_odd h,map_one,div_one]; rfl

end TorsionFields.Budget
