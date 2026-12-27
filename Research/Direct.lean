import Research.Selection
import Research.Analytic
import Research.Coding
import Research.Orbit
import Universal.Quotient

/-! One arithmetic sample gives the requested field itself. Translation of
an input mark is ordinary integer multiplication. The trace on the same
field is used only to reuse the positive-resolvent theorem. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical IsMulCommutative Packet
open Finset IntermediateField Complex

variable (C : Code)

/-- At a programmed integer there is exactly one surviving label in
each active packet. This identity does not require the disk bound. -/
theorem wave_mark (X : ℂ) {S : Finset ℕ} {z : C.Labels} {n : ℕ} (h : C.Mark S z n) :
    C.wave X n = C.sample X S z := by
  have ht (i : ℕ) : C.term i X n = if i ∈ S then
      (scale i (C.packet i) : ℂ) * (C.packet i).value X (z i) else 0 := by
    have he (a : (C.packet i).Tag) :
        kernel (C.prime i ^ 2) ((n : ℂ) - C.residue i a) =
          if i ∈ S ∧ a = z i then 1 else 0 := by
      rw [kernel_hit _ (pow_pos (C.isPrime i).pos _)]
      exact if_congr (C.mark_hit h i a) rfl rfl
    rw [term]
    simp_rw [he]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [wave,tsum_eq_sum (s := S) (fun i hi => (ht i).trans (ite_eq_right hi))]
  exact sum_congr rfl fun i hi => (ht i).trans (ite_eq_left hi)

lemma scale_pos (i : ℕ) (P : Packet) : 0 < scale i P := by
  have := NeZero.pos P.width
  unfold scale; positivity

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : Good x) (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]

lemma freq_pow (i : ℕ) (g : Gal(L/K)) : C.frequency hx L i g ^ (C.packet i).width = 1 := by
  by_cases hi : i ∈ C.support hx L
  · obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
    change C.frequency hx L i (σ.restrictNormal L) ^ _ = _
    rw [← C.freq_reads hx L i hi σ]
    exact (C.packet i).character_pow x hx.2.1 σ
  · simp [frequency,hi]

/-- The Artin coordinates, extended by 1 away from the support. -/
def phases : Gal(L/K) →* C.Labels where
  toFun g i := rootsOfUnity.mkOfPowEq _ (C.freq_pow hx L i g)
  map_one' := funext fun i => rootsOfUnity.coe_injective (map_one (C.frequency hx L i))
  map_mul' g h := funext fun i => rootsOfUnity.coe_injective (map_mul (C.frequency hx L i) g h)

def value (g : Gal(L/K)) := C.sample (algebraMap K ℂ x) (C.support hx L) (C.phases hx L g)

lemma value_one : C.value hx L 1 = C.sample (algebraMap K ℂ x) (C.support hx L) 1 := by
  rw [value,map_one]

theorem value_action (σ : Gal(ℂ/K)) (g : Gal(L/K)) :
    σ (C.value hx L g) = C.value hx L (σ.restrictNormal L * g) := by
  rw [value,value,sample,sample,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,map_ratCast]
  refine congrArg (_ * ·) ((C.packet i).value_action x hx.2.1 σ _ _ ?_)
  change C.frequency hx L i (σ.restrictNormal L * g) = C.frequency hx L i g * C.modeAt hx i σ
  rw [C.freq_reads hx L i hi σ,map_mul,mul_comm]

theorem value_algebraic (g : Gal(L/K)) : IsAlgebraic K (C.value hx L g) := by
  apply IsIntegral.isAlgebraic
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ ((C.packet i).value_integral x hx.2.1 _)
  rw [← map_ratCast (algebraMap K ℂ)]
  exact isIntegral_algebraMap

theorem value_mem (g : Gal(L/K)) : C.value hx L g ∈ L := by
  apply (mem_iff_fixed_complex L (C.value_algebraic hx L g)).mpr
  intro σ hσ
  rw [C.value_action,(AlgEquiv.restrictNormal_eq_one_iff L σ).mpr hσ,one_mul]

lemma trace_self : tracePoint L (C.value hx L 1) = ⟨_,C.value_mem hx L 1⟩ := by
  apply Subtype.ext
  obtain ⟨ι,_,_,τ,hτ,he⟩ := tracePoint_average L (C.value_algebraic hx L 1)
  simpa [fun i => hτ i _ (C.value_mem hx L 1)] using he

theorem value_projected (g : Gal(L/K)) : C.value hx L g = projected L (C.value hx L 1) g := by
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
  rw [projected,trace_self,AlgEquiv.restrictNormalHom_apply]
  exact ((C.value_action hx L σ 1).trans (by rw [mul_one];rfl)).symm

abbrev Harmonic := Σ i : ↥(C.support hx L), (ZMod (C.packet i.val).width)ˣ

def waveWeight (j : C.Harmonic hx L) : ℂ :=
  (scale j.1.val (C.packet j.1.val) : ℂ) * weight (algebraMap K ℂ x) ((C.packet j.1.val).twist j.2)

def waveMode (j : C.Harmonic hx L) : Gal(L/K) →* ℂ := C.frequency hx L j.1.val ^ j.2.val.val

lemma waveWeight_pos (j : C.Harmonic hx L) : 0 < l (C.waveWeight hx L j) := by
  have he : (0 : ℝ) < (scale j.1.val (C.packet j.1.val) : ℝ) := by exact_mod_cast scale_pos _ _
  have hw := weight_pos (C.packet j.1.val).hk hx.2.1 ((C.packet j.1.val).twist j.2)
  rw [waveWeight, ← Complex.ofReal_ratCast]
  simpa only [l, re_ofReal_mul, im_ofReal_mul, mul_add] using mul_pos he hw

lemma expansion (g : Gal(L/K)) : C.value hx L g =
    ∑ j : C.Harmonic hx L, C.waveWeight hx L j * C.waveMode hx L j g := by
  rw [value,sample,← sum_coe_sort,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Packet.value,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [waveWeight,waveMode,MonoidHom.pow_apply,mul_assoc]
  rfl

lemma waveMode_surjective : Function.Surjective (C.waveMode hx L) := by
  intro χ
  let i := C.index hx L χ
  have hw : 1 < (C.packet i).width := by
    unfold Packet.width; have := Nat.factorial_pos (C.packet i).k; omega
  refine ⟨⟨⟨i,C.index_mem hx L χ⟩,1⟩,?_⟩
  change C.frequency hx L i ^ (1 : (ZMod (C.packet i).width)ˣ).val.val = χ
  rw [Units.val_one,(ZMod.val_eq_one hw _).mpr rfl,pow_one]
  exact C.frequency_index hx L χ

/-- Every character occurs with a coefficient in the same open half-plane. -/
theorem positive : Positive (C.value hx L) := by
  intro χ
  obtain ⟨i,rfl⟩ := C.waveMode_surjective hx L χ
  change 0 < l (Hilbert12.resolvent (C.value hx L) _ / _)
  rw [Hilbert12.resolvent_expansion (C.expansion hx L),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),l,re_sum,im_sum,
    ← sum_add_distrib]
  exact sum_pos (fun j _ => C.waveWeight_pos hx L j) ⟨i,by simp⟩

theorem traceConclusion : TraceConclusion L (C.value hx L 1) := by
  apply traceConclusion_of_positive (C.value_algebraic hx L 1)
    (commute_of_mem_abelian L (C.value_mem hx L 1))
  rw [← funext (C.value_projected hx L)]
  exact C.positive hx L

theorem normal : CompletelyNormal L ⟨_,C.value_mem hx L 1⟩ := by
  rw [← trace_self]; exact (C.traceConclusion hx L).2.1

theorem exactField (g : Gal(L/K)) : K⟮C.value hx L g⟯ = L := by
  rw [value_projected]; exact (C.traceConclusion hx L).2.2 g

theorem wave_eq {g : Gal(L/K)} {n : ℕ}
    (h : C.Mark (C.support hx L) (C.phases hx L g) n) :
    C.wave (algebraMap K ℂ x) n = C.value hx L g := C.wave_mark _ h

/-- Multiplication of arguments, not a Galois operation on a constructed extension. -/
theorem translate {g a : Gal(L/K)} {n b : ℕ}
    (h : C.Mark (C.support hx L) (C.phases hx L g) n)
    (hb : C.Multiplier (C.support hx L) (C.phases hx L a) b) :
    C.wave (algebraMap K ℂ x) (↑(b*n : ℕ)) = C.value hx L (a*g) := by
  apply C.wave_eq hx L
  rw [map_mul]; exact C.mark_mul h hb

end TorsionFields.RayWave.Code
