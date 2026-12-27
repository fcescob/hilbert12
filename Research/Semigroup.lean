import Research.System

/-! Multiplicative residue coordinates for normalized projections followed by
Galois translations. All packets, not only their first occurrences, participate. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical IsMulCommutative Packet BigOperators
open Finset IntermediateField

/-- A finite abelian subfield together with an automorphism over the ground field. -/
structure Step (K : Type) [Field K] [Algebra K ℂ] where
  target : IntermediateField K ℂ
  [finite : FiniteDimensional K target]
  [abelian : IsAbelianGalois K target]
  action : Gal(target/K)

attribute [instance] Step.finite Step.abelian

variable {K : Type} [Field K] [Algebra K ℂ]

local instance stepMeetFin (M N : IntermediateField K ℂ) [FiniteDimensional K M] :
    FiniteDimensional K ↥(M ⊓ N) :=
  FiniteDimensional.of_injective (inclusion (inf_le_left : M ⊓ N ≤ M)).toLinearMap
    (inclusion (inf_le_left : M ⊓ N ≤ M)).injective

local instance stepMeetGal (M N : IntermediateField K ℂ) [IsAbelianGalois K M] :
    IsAbelianGalois K ↥(M ⊓ N) :=
  IsAbelianGalois.of_algHom (inclusion (inf_le_left : M ⊓ N ≤ M))

namespace Step

def ofLift (M : IntermediateField K ℂ) [FiniteDimensional K M] [IsAbelianGalois K M]
    (σ : Gal(ℂ/K)) : Step K := ⟨M,σ.restrictNormal M⟩

def lift (s : Step K) : Gal(ℂ/K) := (complex_restrict_surjective s.target s.action).choose

lemma lift_spec (s : Step K) : s.lift.restrictNormal s.target = s.action :=
  (complex_restrict_surjective s.target s.action).choose_spec

lemma ofLift_lift (s : Step K) : ofLift s.target s.lift = s := by
  rw [ofLift,lift_spec]

instance : Mul (Step K) :=
  ⟨fun s t => ofLift (s.target ⊓ t.target) (s.lift * t.lift)⟩

/-- Translate the normalized trace by the given automorphism of its target. -/
def act (s : Step K) (z : ℂ) : ℂ := projected s.target z s.action

end Step

variable (C : Code) [NumberField K] {x : K} (hx : Good x)
  (M N : IntermediateField K ℂ) [FiniteDimensional K M] [IsAbelianGalois K M]
  [FiniteDimensional K N] [IsAbelianGalois K N]

/-- Factorization of an arbitrary packet can be tested at the first occurrence
of its character, so the support intersection theorem applies even to repeats. -/
theorem mode_factors_inf (i : ℕ) :
    (M ⊓ N).fixingSubgroup ≤ (C.modeAt hx i).ker ↔
    M.fixingSubgroup ≤ (C.modeAt hx i).ker ∧ N.fixingSubgroup ≤ (C.modeAt hx i).ker := by
  refine ⟨fun h => ⟨(fixingSubgroup_le inf_le_left).trans h,
    (fixingSubgroup_le inf_le_right).trans h⟩,fun ⟨hm,hn⟩ => ?_⟩
  obtain ⟨χ,hχ⟩ := (C.exists_read_iff hx M i).mpr hm
  let j := C.index hx M χ
  have he : C.modeAt hx j = C.modeAt hx i :=
    MonoidHom.ext fun σ => (C.reads_index hx M χ σ).trans (hχ σ).symm
  have hj : j ∈ C.support hx M := C.index_mem hx M χ
  have hj' : j ∈ C.support hx N := (C.support_iff hx N j).mpr
    ⟨((C.support_iff hx M j).mp hj).1,by rwa [he]⟩
  have hi : j ∈ C.support hx (M ⊓ N) := by
    rw [support_inter]; exact mem_inter.mpr ⟨hj,hj'⟩
  rw [← he]
  exact ((C.support_iff hx (M ⊓ N) j).mp hi).2

/-- The nonzero entries retain the actual residue units of `Code.encode`. -/
def stepTuple (s : Step K) (i : ℕ) : ZMod (C.prime i) :=
  if s.target.fixingSubgroup ≤ (C.modeAt hx i).ker then
    (C.encode i (C.rotations hx.2.1 s.lift i)).val else 0

/-- Any lift computes the same residues. -/
theorem stepTuple_ofLift (σ : Gal(ℂ/K)) (i : ℕ) :
    C.stepTuple hx (Step.ofLift M σ) i =
    if M.fixingSubgroup ≤ (C.modeAt hx i).ker then
      (C.encode i (C.rotations hx.2.1 σ i)).val else 0 := by
  unfold stepTuple
  change (if M.fixingSubgroup ≤ (C.modeAt hx i).ker then _ else _) = _
  split
  next hi =>
    obtain ⟨χ,hχ⟩ := (C.exists_read_iff hx M i).mpr hi
    refine congrArg (fun a => (C.encode i a).val) (rootsOfUnity.coe_injective ?_)
    change C.modeAt hx i (Step.ofLift M σ).lift = C.modeAt hx i σ
    rw [hχ,hχ]
    exact congrArg χ (Step.lift_spec (Step.ofLift M σ))
  next => rfl

lemma support_stepTuple (s : Step K) (i : ℕ) :
    i ∈ C.support hx s.target ↔ C.First hx i ∧ C.stepTuple hx s i ≠ 0 := by
  let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
  rw [support_iff,stepTuple]
  split <;> simp_all only [Units.ne_zero,ne_eq,not_true_eq_false,not_false_eq_true]

/-- Coordinatewise multiplication intersects the fields and composes the
translations there, for every pair of ambient lifts. -/
theorem stepTuple_product (σ τ : Gal(ℂ/K)) :
    C.stepTuple hx (Step.ofLift M σ) * C.stepTuple hx (Step.ofLift N τ) =
    C.stepTuple hx (Step.ofLift (M ⊓ N) (σ * τ)) := by
  funext i
  rw [Pi.mul_apply,stepTuple_ofLift,stepTuple_ofLift,stepTuple_ofLift,mode_factors_inf]
  by_cases hm : M.fixingSubgroup ≤ (C.modeAt hx i).ker <;>
    by_cases hn : N.fixingSubgroup ≤ (C.modeAt hx i).ker <;>
    simp [hm,hn,map_mul]

/-- The completely normal sample distinguishes every automorphism of its field. -/
lemma value_restriction_injective (σ τ : Gal(ℂ/K))
    (h : C.value hx M (σ.restrictNormal M) = C.value hx M (τ.restrictNormal M)) :
    σ.restrictNormal M = τ.restrictNormal M := by
  let z := C.value hx M 1
  have he : σ z = τ z := by
    unfold z
    rw [C.value_action,C.value_action,mul_one,mul_one]; exact h
  have ha : σ.toAlgHom.comp K⟮z⟯.val = τ.toAlgHom.comp K⟮z⟯.val :=
    adjoin_algHom_ext K (by rintro _ rfl; exact he)
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply]
  exact DFunLike.congr_fun ha ⟨a,by rw [show K⟮z⟯ = M from C.exactField hx M 1]; exact a.property⟩

/-- Equality detects the target field as well as equality of the restrictions. -/
theorem stepTuple_eq_iff (σ τ : Gal(ℂ/K)) :
    C.stepTuple hx (Step.ofLift M σ) = C.stepTuple hx (Step.ofLift N τ) ↔
    M = N ∧ σ.restrictNormal M = τ.restrictNormal M := by
  refine ⟨fun h => ?_,fun ⟨e,he⟩ => ?_⟩
  · have hs : C.support hx M = C.support hx N := by
      ext i
      rw [show i ∈ C.support hx M ↔ _ from C.support_stepTuple hx (Step.ofLift M σ) i,
        show i ∈ C.support hx N ↔ _ from C.support_stepTuple hx (Step.ofLift N τ) i,h]
    have he := le_antisymm ((C.support_le_iff hx N M).mp hs.le)
      ((C.support_le_iff hx M N).mp hs.ge)
    subst N
    refine ⟨rfl,C.value_restriction_injective hx M σ τ ?_⟩
    unfold value sample
    refine sum_congr rfl fun i hi => congrArg (_ * ·) (congrArg ((C.packet i).value _) ?_)
    have hu := congrFun h i
    rw [stepTuple_ofLift,stepTuple_ofLift,ite_eq_left ((C.support_iff hx M i).mp hi).2,
      ite_eq_left ((C.support_iff hx M i).mp hi).2] at hu
    have ht := C.faithful i (Units.ext hu)
    apply rootsOfUnity.coe_injective
    change C.frequency hx M i (σ.restrictNormal M) = C.frequency hx M i (τ.restrictNormal M)
    rw [← C.freq_reads hx M i hi σ,← C.freq_reads hx M i hi τ]
    exact congrArg (fun a : (C.packet i).Tag => a.val.val) ht
  · subst N
    rw [Step.ofLift,Step.ofLift,he]

theorem stepTuple_injective : Function.Injective (C.stepTuple hx) := by
  rintro @⟨M,_,_,g⟩ @⟨N,_,_,h⟩ he
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective M g
  obtain ⟨τ,rfl⟩ := complex_restrict_surjective N h
  obtain ⟨e,he'⟩ := (C.stepTuple_eq_iff hx M N σ τ).mp he
  subst N
  exact congrArg (fun a : Gal(M/K) => (⟨M,a⟩ : Step K)) he'

theorem stepTuple_mul (s t : Step K) :
    C.stepTuple hx (s * t) = C.stepTuple hx s * C.stepTuple hx t := by
  exact (C.stepTuple_product hx s.target t.target s.lift t.lift).symm.trans
    (by rw [Step.ofLift_lift,Step.ofLift_lift])

instance : CommSemigroup (Step K) where
  mul_assoc s t u := by
    obtain ⟨C⟩ := codes_exist
    obtain ⟨x,hx⟩ := exists_good K
    apply C.stepTuple_injective hx
    rw [stepTuple_mul,stepTuple_mul,stepTuple_mul,stepTuple_mul,mul_assoc]
  mul_comm s t := by
    obtain ⟨C⟩ := codes_exist
    obtain ⟨x,hx⟩ := exists_good K
    apply C.stepTuple_injective hx
    rw [stepTuple_mul,stepTuple_mul,mul_comm]

/-- The semigroup law is independent of both choices of ambient lift. -/
theorem Step.ofLift_mul (σ τ : Gal(ℂ/K)) :
    Step.ofLift M σ * Step.ofLift N τ = Step.ofLift (M ⊓ N) (σ * τ) := by
  obtain ⟨C⟩ := codes_exist
  obtain ⟨x,hx⟩ := exists_good K
  apply C.stepTuple_injective hx
  rw [stepTuple_mul,stepTuple_product]

/-- The faithful representation in a product of finite residue fields. -/
def stepHom : Step K →ₙ* (∀ i, ZMod (C.prime i)) where
  toFun := C.stepTuple hx
  map_mul' := C.stepTuple_mul hx

section Square

private lemma pow_congr_square {p a b : ℕ} (hp : p.Prime) (h : (a : ZMod p) = b) :
    (a : ZMod (p^2)) ^ p = (b : ZMod (p^2)) ^ p := by
  rw [ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd] at h
  rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd]
  have he := hp.dvd_add_pow_sub_pow_of_dvd ((b : ℤ) - a) (a : ℤ) (r := (p : ℤ)^2)
    ((pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ hp.two_le))
    (by rw [sq]; exact mul_dvd_mul_left _ h)
  simpa only [sub_add_cancel,Nat.cast_pow] using he

/-- Canonically lift each entry to the prime-square modulus used by the wave. -/
def stepSquareTuple (s : Step K) (i : ℕ) : ZMod (C.prime i ^ 2) :=
  ((C.stepTuple hx s i).val : ZMod (C.prime i ^ 2)) ^ C.prime i

theorem stepSquareTuple_reduce (s : Step K) (i : ℕ) :
    ZMod.castHom (dvd_pow_self _ (by decide : 2 ≠ 0)) (ZMod (C.prime i))
      (C.stepSquareTuple hx s i) = C.stepTuple hx s i := by
  let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
  rw [stepSquareTuple,map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card]

theorem stepSquareTuple_injective : Function.Injective (C.stepSquareTuple hx) := by
  intro s t h
  apply C.stepTuple_injective hx
  funext i
  rw [← stepSquareTuple_reduce,← stepSquareTuple_reduce,h]

theorem stepSquareTuple_mul (s t : Step K) :
    C.stepSquareTuple hx (s * t) = C.stepSquareTuple hx s * C.stepSquareTuple hx t := by
  funext i
  rw [Pi.mul_apply,stepSquareTuple,stepSquareTuple,stepSquareTuple,stepTuple_mul,Pi.mul_apply,
    ← mul_pow,← Nat.cast_mul]
  apply pow_congr_square (C.isPrime i)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end Square

section Operators

/-- The completely normal conjugates span every abelian input field. -/
lemma normal_expansion (z : ℂ) (hz : z ∈ M) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → K) (ρ : ι → Gal(ℂ/K)),
      z = ∑ i, algebraMap K ℂ (c i) * C.value hx M ((ρ i).restrictNormal M) := by
  let E := (⊥ : IntermediateField K M)
  let a : M := ⟨z,hz⟩
  obtain ⟨b,hb⟩ := C.normal hx M E
  choose c hc using fun i => IntermediateField.mem_bot.mp ((b.repr a) i).property
  choose ρ hρ using fun i : Gal(M/E) => complex_restrict_surjective M (i.restrictScalars K)
  refine ⟨Gal(M/E),inferInstance,c,ρ,?_⟩
  change M.val a = _
  rw [← b.sum_repr a,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,map_mul,hb,← M.val.commutes,hc]
  refine congrArg (_ * ·) ?_
  rw [C.value_projected hx M ((ρ i).restrictNormal M),projected,trace_self,
    show (ρ i).restrictNormal M = i.restrictScalars K from hρ i]
  rfl

/-- Compute the operator on a whole normal-basis expansion using one common
finite Galois quotient for all summands of the normalized trace. -/
lemma projected_expansion {ι : Type} [Fintype ι] (c : ι → K) (ρ : ι → Gal(ℂ/K))
    (σ : Gal(ℂ/K)) :
    projected N (∑ i, algebraMap K ℂ (c i) * C.value hx M ((ρ i).restrictNormal M))
      (σ.restrictNormal N) =
    ∑ i, algebraMap K ℂ (c i) * C.value hx (M ⊓ N) ((σ * ρ i).restrictNormal ↥(M ⊓ N)) := by
  let r : Gal(ℂ/K) →* Gal(M/K) := AlgEquiv.restrictNormalHom M
  let f (i : ι) (g : Gal(M/K)) := C.value hx M (g * (ρ i).restrictNormal M)
  let z (i : ι) := C.value hx M ((ρ i).restrictNormal M)
  have hf (i : ι) (τ : Gal(ℂ/K)) : τ (z i) = f i (r τ) := C.value_action hx M τ _
  have ha : IsAlgebraic K (∑ i, algebraMap K ℂ (c i) * z i) :=
    (IsIntegral.sum _ fun i _ => IsIntegral.mul isIntegral_algebraMap
      (C.value_algebraic hx M _).isIntegral).isAlgebraic
  have he (τ : Gal(ℂ/K)) : τ (∑ i, algebraMap K ℂ (c i) * z i) =
      ∑ i, algebraMap K ℂ (c i) * f i (r τ) := by
    simp only [map_sum,map_mul,AlgEquiv.commutes,hf]
  rw [projected,AlgEquiv.restrictNormal_apply,
    trace_mean N r ha (fun g => ∑ i, algebraMap K ℂ (c i) * f i g) he,
    expect_sum_comm,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_expect,← trace_mean N r (C.value_algebraic hx M _) (f i) (hf i),
    trace_intersection,map_mul,AlgEquiv.commutes,C.value_action]
  exact congrArg (fun g => algebraMap K ℂ (c i) * C.value hx (M ⊓ N) g)
    (map_mul (AlgEquiv.restrictNormalHom ↥(M ⊓ N)) σ (ρ i)).symm

private lemma value_restrict_congr (e : M = N) (σ : Gal(ℂ/K)) :
    C.value hx M (σ.restrictNormal M) = C.value hx N (σ.restrictNormal N) := by
  subst N
  rfl

/-- The product is composition of actual normalized-trace operators on the
entire maximal abelian extension, not just on the chosen generators. -/
theorem Step.act_mul (s t : Step K) {z : ℂ} (hz : z ∈ KAb K) :
    (s * t).act z = s.act (t.act z) := by
  obtain ⟨C⟩ := codes_exist
  obtain ⟨x,hx⟩ := exists_good K
  obtain ⟨L,_,_,hz⟩ := mem_KAb.mp hz
  obtain ⟨ι,_,c,ρ,hz⟩ := C.normal_expansion hx L z hz
  rw [← s.ofLift_lift,← t.ofLift_lift,Step.ofLift_mul,hz]
  change projected (s.target ⊓ t.target) _ ((s.lift * t.lift).restrictNormal _) =
    projected s.target (projected t.target _ (t.lift.restrictNormal t.target))
      (s.lift.restrictNormal s.target)
  rw [projected_expansion,projected_expansion,projected_expansion]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [mul_assoc]
  exact C.value_restrict_congr hx _ _ (by rw [inf_assoc,inf_comm t.target s.target]) _

include hx in
theorem stepAct_sample (s t : Step K) (n : ℕ) :
    (s * t).act (C.wave (algebraMap K ℂ x) n) =
      s.act (t.act (C.wave (algebraMap K ℂ x) n)) := by
  obtain ⟨_,_⟩ := C.samples_abelian hx.2.1 n
  exact Step.act_mul s t (abelian_le_KAb _ (mem_adjoin_simple_self K _))

include hx in
private lemma stepTarget_le (s t : Step K)
    (h : ∀ n : ℕ, s.act (C.wave (algebraMap K ℂ x) n) = t.act (C.wave (algebraMap K ℂ x) n)) :
    s.target ≤ t.target := by
  have he := h (C.argument hx s.target 1)
  rw [at_argument,Step.act,← value_projected] at he
  rw [← C.exactField hx s.target s.action,he]
  exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (t.action (tracePoint t.target _)).property)

/-- Even comparison on the integer samples alone detects the complete tuple. -/
theorem stepTuple_eq_iff_samples (s t : Step K) :
    C.stepTuple hx s = C.stepTuple hx t ↔
    ∀ n : ℕ, s.act (C.wave (algebraMap K ℂ x) n) = t.act (C.wave (algebraMap K ℂ x) n) := by
  refine ⟨fun h n => by rw [C.stepTuple_injective hx h],fun h => ?_⟩
  have he := le_antisymm (C.stepTarget_le hx s t h) (C.stepTarget_le hx t s fun n => (h n).symm)
  obtain @⟨M,_,_,g⟩ := s
  obtain @⟨N,_,_,g'⟩ := t
  change M = N at he
  subst N
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective M g
  obtain ⟨τ,rfl⟩ := complex_restrict_surjective M g'
  refine (C.stepTuple_eq_iff hx M M σ τ).mpr ⟨rfl,C.value_restriction_injective hx M σ τ ?_⟩
  have hv := h (C.argument hx M 1)
  rw [at_argument] at hv
  exact (C.value_projected hx M _).trans (hv.trans (C.value_projected hx M _).symm)

end Operators

#print axioms stepTuple_injective
#print axioms stepTuple_product
#print axioms Step.ofLift_mul
#print axioms stepSquareTuple_injective
#print axioms stepSquareTuple_mul
#print axioms Step.act_mul
#print axioms stepAct_sample
#print axioms stepTuple_eq_iff_samples
end TorsionFields.RayWave.Code
