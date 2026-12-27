import Universal.PhaseFields
import Universal.Sieve

/-! A row of the table is specified exclusively in the base residue fields.
The auxiliary field and the Frobenius lift occur only in the proof. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField IsDedekindDomain LocalFrobenius
open Polynomial (cyclotomic)
open scoped Classical
attribute [local instance] Ideal.Quotient.field

variable {K : Type} [Field K] [NumberField K] {x : K} {k M : ℕ}
  (A : Budget.Data x) (v : HeightOneSpectrum (𝓞 K))

def pointMod : 𝓞 K ⧸ v.asIdeal :=
  Ideal.Quotient.mk v.asIdeal (⟨(A.D:K)*x,A.integral⟩ : 𝓞 K) / A.D

def Test (p : Block k) (j : ZMod p.m) : Prop :=
  let Φ := cyclotomic p.m (𝓞 K ⧸ v.asIdeal)
  let Q := v.asIdeal.absNorm
  AdjoinRoot.mk Φ (p.frobPolynomial (pointMod A v) Q (Q : ZMod p.m)⁻¹) = AdjoinRoot.root Φ ^ j.val

variable [Algebra K ℂ] {L : IntermediateField K ℂ} {a : Fin k → Block k}

def Row {G : Type} (g : G) (r : Entry G M a) : Prop :=
  r.1 = g ∧ r.2.1.val = (v.asIdeal.absNorm : ZMod M) ∧
  ∀ i, ∃ j, Test A v (a i) j ∧ (r.2.2 i).val.val = principal (a i).m ^ j.val

variable {A v} {E : IntermediateField K ℂ} [NumberField E]
  {w : HeightOneSpectrum (𝓞 E)} [w.asIdeal.LiesOver v.asIdeal]
  {σ : Gal(ℂ/K)} {p : Block k}

omit [w.asIdeal.LiesOver v.asIdeal] in
lemma pointMod_eq (G : GoodPrime p x v w) (hD : (A.D:𝓞 K) ∉ v.asIdeal) :
    pointMod A v = G.residue := by
  have h : x * ((A.D : 𝓞 K) : K) = ((⟨(A.D:K)*x,A.integral⟩ : 𝓞 K) : K) := by
    change x * algebraMap (𝓞 K) K (↑A.D) = (A.D:K)*x
    rw [map_natCast,mul_comm]
  rw [GoodPrime.residue,reduction_fraction (n := ⟨_,A.integral⟩) _ _ hD h,map_natCast]; rfl

lemma test_iff (hx : ‖algebraMap K ℂ x‖ < 1) (G : GoodPrime p x v w)
    (hD : (A.D:𝓞 K) ∉ v.asIdeal) (s : Lift v w σ) (j : ZMod p.m) :
    Test A v p j ↔ j = p.frobIndex x hx σ := by
  unfold Test
  rw [pointMod_eq G hD]
  exact G.read_index hx s j

omit [NumberField K] [Algebra K ℂ] in
lemma order_not_mem {m M : ℕ} (hm : m ∣ M) (hM : (M : 𝓞 K) ∉ v.asIdeal) :
    (m : 𝓞 K) ∉ v.asIdeal := by
  obtain ⟨b,rfl⟩ := hm
  rw [Nat.cast_mul] at hM
  exact fun h => hM (v.asIdeal.mul_mem_right _ h)

omit [NumberField E] in
lemma power_eq [NeZero M] (hM : (M : 𝓞 K) ∉ v.asIdeal) (hE : principal M ∈ E)
    (s : Lift v w σ) : (cyc M σ.toRingEquiv).val = (v.asIdeal.absNorm : ZMod M) := by
  apply ZMod.val_injective M
  apply (principal_primitive M).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyc_spec σ.toRingEquiv (principal_primitive M).pow_eq_one,ZMod.val_natCast]
  refine (s.on_torsion (principal_primitive M).pow_eq_one hE hM).trans ?_
  exact (pow_mod_orderOf (principal M) v.asIdeal.absNorm).symm.trans (by
    rw [← (principal_primitive M).eq_orderOf])

omit [w.asIdeal.LiesOver v.asIdeal] in
lemma above (E : IntermediateField K ℂ) [NumberField E] [FiniteDimensional K E]
    (v : HeightOneSpectrum (𝓞 K)) : ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q,_,hq,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 E)) (by
    rw [Ideal.under,Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E))]
    exact bot_le)
  have : Q.LiesOver v.asIdeal := ⟨h.symm⟩
  exact ⟨⟨Q,hq,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,this⟩

variable [Normal K L] [NeZero M] {e : Fin k → 𝓞 K}

/-- The arithmetic label, norm power and one modular-polynomial test per factor
recover the simultaneous tuple, including where the cyclotomic algebra splits. -/
theorem row_iff (hx : ‖algebraMap K ℂ x‖ < 1) (he : ∀ i, Exclusion A (a i) (e i))
    (hd : ∀ i, (a i).m ∣ M) (hv : bad A M e ∉ v.asIdeal)
    (hM : principal M ∈ E) (hE : ∀ i, Holds x (a i) E)
    (s : Lift v w σ) (r : Product L M a) :
    Row A v (σ.restrictNormal L) r ↔ r = tuple x hx L M a σ := by
  obtain ⟨h2,hD,hm,hu⟩ := not_mem_bad.mp hv
  have G i := goodPrime A (a i) _ (he i) (hE i) v w h2 hD (order_not_mem (hd i) hm) (hu i)
  have hc := power_eq hm hM s
  constructor
  · rintro ⟨hl,ht,h⟩
    refine Prod.ext hl (Prod.ext (Units.ext (ht.trans hc.symm)) ?_)
    funext i
    obtain ⟨j,hj,hz⟩ := h i
    rw [(test_iff hx (G i) hD s j).mp hj,← Block.phase_eq_frobIndex] at hz
    exact rootsOfUnity.coe_injective hz
  · rintro rfl
    exact ⟨rfl,hc,fun i => ⟨_,(test_iff hx (G i) hD s _).mpr rfl,
      (a i).phase_eq_frobIndex x hx σ⟩⟩

end TorsionFields.Ground
