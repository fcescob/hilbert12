import Universal.Artin
import Universal.OrbitPolynomial

/-! Notation and consequences for a prescribed quotient of a signed ray group.
Its field and Artin identification are consequences, not additional inputs. -/
noncomputable section
namespace TorsionFields.Ray
open Hilbert12 IntermediateField Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {m : Modulus K}
  {G : Type} [Group G] (q : RayClass m →* G) (hq : Function.Surjective q)

abbrev target (q : RayClass m →* G) := quotientField m q.ker

/-- The arithmetic identification associated to the user's quotient. -/
def identify (hq : Function.Surjective q) : G ≃* Gal(target q/K) := by
  let a := label (quotient_le m q.ker)
  let φ := q.liftOfSurjective hq ⟨a,(label_kernel m q.ker).ge⟩
  have he (g : RayClass m) : φ (q g) = a g := MonoidHom.liftOfRightInverse_comp_apply ..
  refine MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one _).mpr ?_,?_⟩
  · intro g hg
    obtain ⟨b,rfl⟩ := hq g
    rw [he] at hg
    exact MonoidHom.mem_ker.mp (show b ∈ q.ker by
      rw [← label_kernel m q.ker]
      exact MonoidHom.mem_ker.mpr hg)
  · intro g
    obtain ⟨b,rfl⟩ := label_onto (quotient_le m q.ker) g
    exact ⟨q b,he b⟩

lemma identify_apply (g : RayClass m) :
    identify q hq (q g) = label (quotient_le m q.ker) g := by
  change (q.liftOfSurjective hq ⟨label (quotient_le m q.ker),(label_kernel m q.ker).ge⟩) (q g) = _
  exact MonoidHom.liftOfRightInverse_comp_apply ..

lemma identify_classOf (σ : Gal(ℂ/K)) :
    identify q hq (q (classOf m σ)) = σ.restrictNormal (target q) := by
  rw [identify_apply,label_classOf]

include hq in
lemma target_degree : finrank K (target q) = Nat.card G := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (identify q hq).symm.toEquiv

/-- The exact field, all labels, the normality and the actual arithmetic action
on the prescribed quotient, including ideals bad for some auxiliary expression. -/
structure Output [Fintype G] (z : ℂ) (V : G → ℂ) : Prop where
  contained : target q ≤ K⟮z⟯
  formula : ∀ g, V g = projected (target q) z (identify q hq g)
  normal : CompletelyNormal (target q) (tracePoint (target q) z)
  exactField : ∀ g, K⟮V g⟯ = target q
  distinct : Function.Injective V
  polynomial : ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ P.natDegree = Fintype.card G ∧
    P.map (algebraMap K ℂ) = ∏ g : G, (Polynomial.X - Polynomial.C (V g))
  mem : ∀ g, V g ∈ target q
  translates : ∀ a g, (identify q hq a ⟨V g, mem g⟩ : ℂ) = V (a*g)
  reciprocity : ∀ (I : PrimeTo m) g,
    (label (quotient_le m q.ker) (idealClass m I) ⟨V g, mem g⟩ : ℂ) = V (q (idealClass m I)*g)
  arithmetic : ∀ P : PrimeTo m, P.val.IsPrime →
    IsArithmeticFrobenius (target q) P.val (identify q hq (q (idealClass m P)))

theorem output [Fintype G] {z : ℂ} {V : G → ℂ} (ht : TraceConclusion (target q) z)
    (hV : ∀ g, V g = projected (target q) z (identify q hq g)) : Output q hq z V := by
  have hm (g : G) : V g ∈ target q := by
    rw [hV]
    exact (identify q hq g (tracePoint (target q) z)).property
  have he (a g : G) : (identify q hq a ⟨V g,hm g⟩ : ℂ) = V (a*g) := by
    have he' : (⟨V g,hm g⟩ : target q) = identify q hq g (tracePoint (target q) z) :=
      Subtype.ext (hV g)
    rw [he',hV,map_mul]; rfl
  refine ⟨ht.1,hV,ht.2.1,fun g => by rw [hV]; exact ht.2.2 _,?_,?_,hm,he,?_,?_⟩
  · intro a b h
    rw [hV,hV] at h
    exact (identify q hq).injective (ht.injective h)
  · obtain ⟨P,hP,hir,hd,hprod⟩ := ht.orbit_polynomial
    rw [target_degree q hq,Nat.card_eq_fintype_card] at hd
    refine ⟨P,hP,hir,hd,hprod.trans ?_⟩
    symm
    exact Fintype.prod_equiv (identify q hq).toEquiv _ _ fun g => by rw [hV]; rfl
  · intro I g
    rw [← identify_apply q hq]
    exact he _ _
  · intro P hp
    rw [identify_apply]
    exact frobenius _ P hp

end TorsionFields.Ray
