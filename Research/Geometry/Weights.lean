import Research.Geometry.Cancellation
import Research.Geometry.DiagonalFromUnitsRatios
import Research.Geometry.OrbitFamilies

/-! Characters of the monoid of return ideals. A powered relation records
its numerator and denominator separately, without assuming integrality
of the weight. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField TorsionFields.Rigidity.CM Filter
open RayClass (integralUnitToFieldUnit toPrincipalIdeal_eq_one_iff_mem_integralUnits)
open scoped Classical Pointwise nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D]

/-- The arithmetic ideal relation `a / b = (α)`. -/
def PrincipalRatio (a b : Id K) (α : Kˣ) : Prop :=
  IdeleGroup.fractionalIdeal (idealIdele K a / idealIdele K b) = toPrincipalIdeal (𝓞 K) K α

lemma principalRatio_iff (a b : Id K) (α : Kˣ) : PrincipalRatio a b α ↔
    (a.val : Fractional K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * (b.val : Fractional K) := by
  rw [PrincipalRatio,map_div,div_eq_iff_eq_mul,← Units.val_inj,Units.val_mul,
    idealIdele_fractionalIdeal,idealIdele_fractionalIdeal,coe_toPrincipalIdeal]

lemma PrincipalRatio.pow {a b : Id K} {α : Kˣ} (h : PrincipalRatio a b α) (m : ℕ) :
    PrincipalRatio (a^m) (b^m) (α^m) := by
  rw [PrincipalRatio,map_pow,map_pow,← div_pow,map_pow,map_pow,h]

/-- The values away from the submonoid are immaterial. Keeping a total
function permits statements along filters that meet the submonoid eventually. -/
structure IdealCharacter (K D : Type) [Field K] [NumberField K] [Field D] where
  domain : Submonoid (Id K)
  value : Id K → Dˣ
  mul : ∀ a ∈ domain, ∀ b ∈ domain, value (a*b) = value a * value b

namespace IdealCharacter
variable (χ : IdealCharacter K D) {a b : Id K}

@[simp] lemma one : χ.value 1 = 1 := by
  have h := χ.mul 1 χ.domain.one_mem 1 χ.domain.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma pow (ha : a ∈ χ.domain) (m : ℕ) : χ.value (a^m) = χ.value a ^ m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,χ.one]
  | succ m ih => rw [pow_succ,χ.mul _ (χ.domain.pow_mem ha m) a ha,ih,pow_succ]

variable [NumberField D] (j : Emb K → K →ₐ[ℚ] D)

def WeightLaw (b : ℕ) (n : Emb K → ℤ) : Prop :=
  ∀ a ∈ χ.domain, ∀ c ∈ χ.domain, ∀ α : Kˣ, PrincipalRatio a c α →
    (χ.value a / χ.value c) ^ b = principalWeight j n α

variable {χ j} {n : Emb K → ℤ} {m : ℕ}

lemma WeightLaw.units (h : χ.WeightLaw j m n) (ε : (𝓞 K)ˣ) :
    principalWeight j n (integralUnitToFieldUnit ε) = 1 := by
  have hv : PrincipalRatio 1 1 (integralUnitToFieldUnit ε) := by
    rw [PrincipalRatio,div_self',map_one]
    exact ((toPrincipalIdeal_eq_one_iff_mem_integralUnits _).mpr ⟨ε,rfl⟩).symm
  exact (h _ χ.domain.one_mem _ χ.domain.one_mem _ hv).symm.trans
    (by rw [div_self',one_pow])

lemma principalWeight_zsmul (j : Emb K → K →ₐ[ℚ] D) (n : Emb K → ℤ) (m : ℕ) (α : Kˣ) :
    principalWeight j ((m : ℤ) • n) α = principalWeight j n α ^ m := by
  exact (character_smul _ _ _).trans (zpow_natCast _ _)

lemma WeightLaw.of_integral {w : Emb K → ℤ} (h : χ.WeightLaw j m n)
    (he : ∀ τ, n τ = m * w τ) {α : Kˣ} (ha : a ∈ χ.domain) (hb : b ∈ χ.domain)
    (hr : PrincipalRatio a b α) :
    (χ.value a / χ.value b) ^ m = principalWeight j w α ^ m := by
  have hn : n = (m : ℤ) • w := funext fun τ => he τ
  rw [h a ha b hb α hr,hn,principalWeight_zsmul]

theorem WeightLaw.allowed {J : Type} [Fintype J] {A : J → Row K} {r : Set (Emb K) → ℕ}
    {e : Emb K} (i : J) (h : χ.WeightLaw j m ((m : ℤ) • indicator (A i)))
    (hm : 0 < m) (ι : Emb D) (hj : ∀ τ, ι.comp (j τ) = τ)
    (hg : GridCounts Aut e A r) : Allowed (Fintype.card J) (A i) := by
  have hu (ε : (𝓞 K)ˣ) : IsOfFinOrder (∏ τ : Emb K, τ (ε : K) ^ indicator (A i) τ) := by
    have he := h.units ε
    rw [principalWeight_zsmul] at he
    have h' := congrArg (Units.map ι.toMonoidHom) he
    rw [map_pow,principalWeight_map ι j hj,map_one] at h'
    have h'' := congrArg Units.val h'
    rw [Units.val_pow_eq_pow_val,principalWeight_val,Units.val_one] at h''
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,h''⟩
  rcases (isOfFinOrder_indicator_iff ⟨e,hg.base i⟩).mp hu with he | hh
  · exact Or.inl he
  · exact Or.inr ⟨hh,hg.orbit_ncard_le i hh.isHalf⟩

theorem WeightLaw.kernel_ratio {w : Emb K → ℤ} {S : Set (Row K)}
    (h : χ.WeightLaw j m ((m : ℤ) • w)) (hw : w ∈ rowLattice S)
    (ha : a ∈ χ.domain) (hb : b ∈ χ.domain) (hr : KernelRatio S a b)
    (ι : Emb D) (hj : ∀ τ, ι.comp (j τ) = τ) :
    χ.value a ^ m = χ.value b ^ m := by
  obtain ⟨α,hα,hker⟩ := hr
  rw [IdeleGroup.fractionalIdeal_principalIdele] at hα
  have he : principalWeight j w α = 1 := by
    apply Units.map_injective (f := ι.toMonoidHom) ι.injective
    rw [map_one,principalWeight_map ι j hj]
    exact hker w hw
  rw [← div_eq_one,← div_pow,h a ha b hb α hα,principalWeight_zsmul,he,one_pow]

end IdealCharacter

lemma MovingIdeals.principalRatio (u : IdeleGroup K) (M : MovingIdeals u) (n k : Level K) :
    PrincipalRatio (M.a n) (M.a k) (M.α n / M.α k) := by
  have h (s : Level K) : IdeleGroup.fractionalIdeal (idealIdele K (M.a s)) /
      IdeleGroup.fractionalIdeal u = toPrincipalIdeal (𝓞 K) K (M.α s) := by
    have hs := M.congruent s
    rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at hs
    have hu : idealIdele K (M.a s) / u / IdeleGroup.principalIdele K (M.α s) ∈
        IdeleGroup.integralAtFinitePlaces := RayClass.finiteCongruenceSubgroup_le_integralSubgroup _ hs.2
    rwa [← IdeleGroup.fractionalIdeal_ker,MonoidHom.mem_ker,map_div,map_div,
      IdeleGroup.fractionalIdeal_principalIdele,div_eq_one] at hu
  rw [PrincipalRatio,map_div,map_div,← h,← h,div_div_div_cancel_right]

#print axioms IdealCharacter.WeightLaw.allowed
#print axioms IdealCharacter.WeightLaw.kernel_ratio
#print axioms MovingIdeals.principalRatio
end TorsionFields.Geometry
