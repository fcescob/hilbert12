import Research.Geometry.KernelPairs
import Research.Geometry.LocalPowers
import Research.Geometry.LocalProductsCriterion

/-! From equality of geometric operators on principal ratios to the finite
image of every local kernel, with a uniform exponent. Then only a cofinite
pointwise test is needed for the full upper bound. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge Filter AlgebraicGeometry IntermediateField
open scoped Classical NumberField IsMulCommutative

variable {K : Type} [Field K] [NumberField K] {u : IdeleGroup K}

lemma MovingIdeals.eventually_label (M : MovingIdeals u) (m : Modulus K) :
    ∀ᶠ n in atTop, ∃ a : PrimeTo m, M.a n = awayId a ∧ idealClass m a = ideleLabel m u := by
  filter_upwards [eventually_ge_atTop (finiteExponents m)] with n hn
  have h : (M.a n).val ∈ PrimeTo m := by
    refine mem_primeTo_iff_no_common_maximal.mpr ⟨nonZeroDivisors.coe_ne_zero _,fun P hP hp => ?_⟩
    let v : Place K := ⟨P,hP.isPrime,ne_bot_of_le_ne_bot m.finite_ne_bot hp⟩
    exact M.avoids n v (Finsupp.support_mono hn ((mem_finiteExponents_support m v).mpr
      (Ideal.dvd_iff_le.mpr hp)))
  let a : PrimeTo m := ⟨_,h⟩
  refine ⟨a,rfl,?_⟩
  have he : ideleModulus m ≤ RayClass.Modulus.narrowOfFinite n := ⟨hn,fun _ _ => Finset.mem_univ _⟩
  have he' := ideleLabel_of_congruent m (RayClass.Modulus.ideleCongruenceSubgroup_antitone he
    (M.congruent n))
  rw [map_div,map_div,ideleLabel_principal,div_one,div_eq_one] at he'
  exact (ideleLabel_idealIdele m a).symm.trans he'

namespace Model
variable [Algebra K ℂ] (Y : Model K) {P : Y.Pt ℂ} {m : Modulus K} {S : Set (Row K)}

lemma act_eq_of_period (hp : Y.Period m P) (a b : PrimeTo m)
    (he : idealClass m a = idealClass m b) : Y.act (awayId a) P = Y.act (awayId b) P :=
  hp _ _ ⟨1,m,by rw [OneMemClass.coe_one,one_mul],rfl,a,b,(one_mul _).symm,(one_mul _).symm,he⟩

/-- The arithmetic representative of a ray class already computes the
point action at *any* period of that point. -/
theorem act_of_period (hp : Y.Period m P) (hd : Y.Defined P) (a : PrimeTo m)
    (ha : idealClass m a = ideleLabel m u) (σ : Gal(ℂ/K))
    (hσ : σ.restrictNormal (KAb K) = recK K u) : Y.act (awayId a) P = Y.change σ.toAlgHom P := by
  obtain ⟨M⟩ := movingIdeals_nonempty u
  obtain ⟨n,he,b,hb,hb'⟩ := ((Y.eventually_act M σ hσ hd (Y.periodic_finiteOrbit ⟨m,hp⟩)).and
    (M.eventually_label m)).exists
  rw [hb] at he
  exact (Y.act_eq_of_period hp a b (ha.trans hb'.symm)).trans he

lemma period_cancel {a b c : PrimeTo m} (hp : Y.Period m P)
    (he : idealClass m a / idealClass m b = idealClass m c)
    (hf : Y.act (awayId a) P = Y.act (awayId b) P) : Y.act (awayId c) P = P := by
  obtain ⟨d,_,hd⟩ := idealClass_exists_integral_coprime_aux m 1 one_ne_zero (idealClass m b)⁻¹
  have ha := Y.act_eq_of_period hp c (a*d) (by rw [map_mul,hd,← he,div_eq_mul_inv])
  have hb := Y.act_eq_of_period hp (b*d) 1 (by rw [map_mul,hd,mul_inv_cancel,map_one])
  rw [show awayId (a*d) = awayId a * awayId d from rfl,Y.act_mul,hf] at ha
  rw [show awayId (b*d) = awayId b * awayId d from rfl,Y.act_mul,
    show awayId (1 : PrimeTo m) = 1 from rfl,Y.act_one] at hb
  exact ha.trans hb

/-- Equality of the prime-to-level ideal operators for ratios in the global
character kernel. The finite level is independent of the test point. -/
def Cancels (S : Set (Row K)) : Prop := ∃ m : Modulus K, ∀ a b : PrimeTo m,
  idealClass m a = idealClass m b → KernelRatio S (awayId a) (awayId b) →
  ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.act (awayId a) P = Y.act (awayId b) P

/-- A single exponent kills the action of the *whole* local product.
Bounded exponent alone does not give a finite image for that product. -/
theorem Cancels.exponent (h : Y.Cancels S) : ∃ n : ℕ, 0 < n ∧
    ∀ u ∈ localKernel S, recKOn Y.periodicField_le_KAb u ^ n = 1 := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn,hu⟩ := exists_uniform_kernel_pairs S m
  refine ⟨n,hn,fun u hU => ?_⟩
  rw [← map_pow,recKOn_eq_one_iff,fixes_iff_le _ Y.periodicField_le_KAb,Y.periodicField_le]
  rintro P hd ⟨f,hf⟩
  let r := m.lcm f
  have hm' : m.Divides r := m.divides_lcm_left f
  have hf' : f.Divides r := m.divides_lcm_right f
  obtain ⟨a,b,hab,he,he'⟩ := hu u hU r
  have h (g : Modulus K) (hg : g.Divides r) :
      idealClass g (primeToMap hg a) / idealClass g (primeToMap hg b) = ideleLabel g (u^n) := by
    rw [← rayClassMap_idealClass,← rayClassMap_idealClass]
    exact (map_div (rayClassMap hg) (idealClass r a) (idealClass r b)).symm.trans
      ((congrArg (rayClassMap hg) he).trans (ideleLabel_mono hg _))
  have hall := hm _ _ (div_eq_one.mp ((h m hm').trans he')) hab P (Y.periodic_finiteOrbit ⟨f,hf⟩)
  obtain ⟨c,_,hc⟩ := idealClass_exists_integral_coprime_aux f 1 one_ne_zero (ideleLabel f (u^n))
  have hfix := Y.period_cancel hf ((h f hf').trans hc.symm) hall
  obtain ⟨σ,hσ⟩ := complex_restrict_surjective (KAb K) (recK K (u^n))
  have hσp := (Y.act_of_period hf hd c hc σ hσ).symm.trans hfix
  have hle := (Y.periodicField_le _).mp Y.periodicField_le_KAb P hd ⟨f,hf⟩
  rw [← fixes_iff_le _ hle,← hσ]
  exact fun z hz => Subtype.ext ((AlgEquiv.restrictNormalHom_apply _ σ z).trans
    ((Y.change_eq_iff _ _).mp hσp z hz))

theorem Cancels.finite_blocks (h : Y.Cancels S) (v : Place ℚ) :
    Finite ((blockKernel S v).map (recKOn Y.periodicField_le_KAb)) := by
  obtain ⟨_,hn,hx⟩ := h.exponent Y
  exact blockKernel_finite_map_of_pow_eq_one _ _ _ hn fun x h => hx x (blockKernel_le_localKernel S v h)

theorem Cancels.finiteOver_iff (h : Y.Cancels S) (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    FiniteOver Y.periodicField (rowFields S) ↔
    ∀ᶠ v in cofinite, ∀ u ∈ blockKernel S v, Fixes (recK K u) Y.periodicField := by
  rw [finiteOver_rowFields_iff_finite_blockKernel Y.periodicField_le_KAb hS,
    and_iff_right (h.finite_blocks Y)]
  refine eventually_congr (Eventually.of_forall fun _ => ?_)
  rw [Subgroup.map_eq_bot_iff]
  exact ⟨fun g u hu => (recKOn_eq_one_iff _ _).mp (g hu),
    fun g u hu => (recKOn_eq_one_iff _ _).mpr (g u hu)⟩

#print axioms act_of_period
#print axioms Cancels.exponent
#print axioms Cancels.finiteOver_iff
end Model
end TorsionFields.Geometry
