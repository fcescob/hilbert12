import Research.Geometry.PrincipalWeights

/-! A character on return ideals, pulled back to a character on signed ray
elements. Only principal ideals in a prescribed ray have to return. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] {m : Modulus K}
  {a b c d : Id K} {x y : Kˣ}

lemma PrincipalRatio.mul (h : PrincipalRatio a b x) (h' : PrincipalRatio c d y) :
    PrincipalRatio (a*c) (b*d) (x*y) := by
  rw [PrincipalRatio,map_mul,map_mul,mul_div_mul_comm,map_mul,h,h',map_mul]

lemma PrincipalRatio.eq_cross (h : PrincipalRatio a b x) (h' : PrincipalRatio c d x) :
    a*d = c*b := by
  have he : IdeleGroup.fractionalIdeal (idealIdele K a) * IdeleGroup.fractionalIdeal (idealIdele K d) =
      IdeleGroup.fractionalIdeal (idealIdele K c) * IdeleGroup.fractionalIdeal (idealIdele K b) := by
    rw [PrincipalRatio,map_div] at h h'
    exact div_eq_div_iff_mul_eq_mul.mp (h.trans h'.symm)
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective (K := K)
  dsimp only
  rw [← idealIdele_fractionalIdeal,← idealIdele_fractionalIdeal,map_mul,map_mul,map_mul,map_mul,he]

namespace IdealCharacter
variable (χ : IdealCharacter K D)

def Covers (m : Modulus K) : Prop := ∀ a : PrimeTo m, idealClass m a = 1 → awayId a ∈ χ.domain

lemma Covers.mono {χ : IdealCharacter K D} (h : χ.Covers m) {n : Modulus K} (hmn : m.Divides n) :
    χ.Covers n := by
  intro a ha
  exact h (primeToMap hmn a) (by rw [← rayClassMap_idealClass,ha,map_one])

lemma value_div_eq (ha : a ∈ χ.domain) (hb : b ∈ χ.domain) (hc : c ∈ χ.domain) (hd : d ∈ χ.domain)
    (h : PrincipalRatio a b x) (h' : PrincipalRatio c d x) :
    χ.value a / χ.value b = χ.value c / χ.value d := by
  rw [div_eq_div_iff_mul_eq_mul,← χ.mul _ ha _ hd,← χ.mul _ hc _ hb,h.eq_cross h']

variable {χ}

private lemma Covers.ratio (h : χ.Covers m) (α : principalRayUnits m) :
    ∃ a b : Id K, a ∈ χ.domain ∧ b ∈ χ.domain ∧ PrincipalRatio a b α.val := by
  obtain ⟨a,b,hab,ha,hb⟩ := exists_principalRatio_of_ray (mem_principalRayUnits.mp α.property)
  exact ⟨_,_,h a ha,h b hb,hab⟩

private lemma Covers.exists_value (h : χ.Covers m) (α : principalRayUnits m) :
    ∃ z : Dˣ, ∀ a ∈ χ.domain, ∀ b ∈ χ.domain, PrincipalRatio a b α.val → z = χ.value a / χ.value b := by
  obtain ⟨a,b,ha,hb,hr⟩ := h.ratio α
  exact ⟨_,fun _ hc _ hd h' => χ.value_div_eq ha hb hc hd hr h'⟩

/-- The value is independent of the numerator and denominator, even if they
are not prime to the chosen ray. -/
def Covers.onRay (h : χ.Covers m) : principalRayUnits m →* Dˣ :=
  MonoidHom.mk' (fun α => (h.exists_value α).choose) fun α β => by
    obtain ⟨a,b,ha,hb,hr⟩ := h.ratio α
    obtain ⟨c,d,hc,hd,hs⟩ := h.ratio β
    rw [(h.exists_value α).choose_spec _ ha _ hb hr,
      (h.exists_value β).choose_spec _ hc _ hd hs,
      (h.exists_value (α*β)).choose_spec _ (χ.domain.mul_mem ha hc) _ (χ.domain.mul_mem hb hd)
        (hr.mul hs),χ.mul _ ha _ hc,χ.mul _ hb _ hd,mul_div_mul_comm]

lemma Covers.onRay_apply (h : χ.Covers m) (α : principalRayUnits m) (ha : a ∈ χ.domain)
    (hb : b ∈ χ.domain) (hr : PrincipalRatio a b α.val) : h.onRay α = χ.value a / χ.value b :=
  (h.exists_value α).choose_spec _ ha _ hb hr

lemma Covers.onRay_one_of_unit (h : χ.Covers m) (α : principalRayUnits m)
    (hu : toPrincipalIdeal (𝓞 K) K α.val = 1) : h.onRay α = 1 := by
  have he : PrincipalRatio 1 1 α.val := by rw [PrincipalRatio,div_self',map_one,hu]
  rw [h.onRay_apply α χ.domain.one_mem χ.domain.one_mem he,div_self']

#print axioms Covers.onRay_apply
#print axioms Covers.onRay_one_of_unit
end IdealCharacter
end TorsionFields.Geometry
