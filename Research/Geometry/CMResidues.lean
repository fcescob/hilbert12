import Research.Geometry.Base
import Research.Geometry.ConductorPower

/-! Integral finite idèles and their simultaneous reductions modulo rational integers.
The local bound is the valuation of the integer itself, including all ramification. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open IsDedekindDomain HeightOneSpectrum ConductorPower
open scoped Classical NumberField Valued

variable {E : Type} [Field E] [NumberField E] {x y : FiniteIdeleGroup E} {m n : ℕ}

/-- The components must be integral, but need not be local units. -/
def Integral (x : FiniteIdeleGroup E) : Prop :=
  ∀ w : Place E, (x w).val ∈ w.adicCompletionIntegers E

lemma Integral.le_one (hx : Integral x) (w : Place E) : Valued.v (x w).val ≤ 1 :=
  (mem_adicCompletionIntegers _ _ w).mp (hx w)

lemma Integral.one : Integral (1 : FiniteIdeleGroup E) := fun w =>
  (w.adicCompletionIntegers E).one_mem

lemma Integral.mul (hx : Integral x) (hy : Integral y) : Integral (x * y) := fun w =>
  (w.adicCompletionIntegers E).mul_mem _ _ (hx w) (hy w)

lemma Integral.pow (hx : Integral x) (k : ℕ) : Integral (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

lemma integral_iff_count_nonneg : Integral x ↔ ∀ w : Place E,
    0 ≤ FractionalIdeal.count E w (FiniteIdeleGroup.fractionalIdeal x).val := by
  apply forall_congr'
  intro w
  have h := IdeleGroup.count_fractionalIdeal (1, x) w
  change FractionalIdeal.count E w (FiniteIdeleGroup.fractionalIdeal x).val =
    (FiniteIdeleGroup.localOrder w (x w)).toAdd at h
  rw [h, FiniteIdeleGroup.localOrder_apply, neg_nonneg,
    WithZero.log_le_iff_le_exp ((Valued.v.ne_zero_iff).mpr (x w).ne_zero),
    WithZero.exp_zero, mem_adicCompletionIntegers]

lemma Integral.of_fractionalIdeal {I : Ideal (𝓞 E)}
    (h : (FiniteIdeleGroup.fractionalIdeal x).val = I) : Integral x := by
  rw [integral_iff_count_nonneg, h]
  exact fun w => FractionalIdeal.count_coe_nonneg E w I

lemma Integral.of_mem_integralSubgroup (h : x ∈ FiniteIdeleGroup.integralSubgroup) :
    Integral x := by
  intro w
  rw [mem_adicCompletionIntegers]
  exact (adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
    ((FiniteIdeleGroup.mem_integralSubgroup_iff x).mp h w)).le

lemma mem_integralSubgroup_iff_integral :
    x ∈ FiniteIdeleGroup.integralSubgroup ↔ Integral x ∧ Integral x⁻¹ := by
  constructor
  · intro h
    exact ⟨.of_mem_integralSubgroup h, .of_mem_integralSubgroup
      (FiniteIdeleGroup.integralSubgroup.inv_mem h)⟩
  · rintro ⟨hx, hi⟩
    exact (FiniteIdeleGroup.mem_integralSubgroup_iff x).mpr fun w => ⟨hx w, hi w⟩

lemma Integral.principal {u : Eˣ} {a : 𝓞 E} (ha : u.val = algebraMap (𝓞 E) E a) :
    Integral (IdeleGroup.principalIdele E u).2 := by
  intro w
  change algebraMap E (w.adicCompletion E) u.val ∈ w.adicCompletionIntegers E
  rw [ha, ← IsScalarTower.algebraMap_apply]
  exact w.coe_mem_adicCompletionIntegers a

lemma Integral.finitePlaceIdele (w : Place E) {u : (w.adicCompletion E)ˣ}
    (hu : u.val ∈ w.adicCompletionIntegers E) : Integral (IdeleGroup.finitePlaceIdele w u).2 := by
  intro v
  change (IdeleGroup.finiteComponent v (IdeleGroup.finitePlaceIdele w u)).val ∈ _
  by_cases hv : v = w
  · subst v
    rwa [IdeleGroup.finitePlaceIdele_finiteComponent_same]
  rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne w v u hv]
  exact (v.adicCompletionIntegers E).one_mem

lemma integral_iff_fractionalIdeal_le_one :
    Integral x ↔ (FiniteIdeleGroup.fractionalIdeal x).val ≤ 1 := by
  rw [FractionalIdeal.le_one_iff_exists_coeIdeal]
  constructor
  · intro hx
    let c (w : Place E) := FractionalIdeal.count E w (FiniteIdeleGroup.fractionalIdeal x).val
    let f := (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 E)) E).toMonoidHom
    refine ⟨∏ᶠ w : Place E, w.asIdeal ^ (c w).toNat, ?_⟩
    change f _ = _
    rw [f.map_finprod_of_injective FractionalIdeal.coeIdeal_injective]
    refine Eq.trans ?_ (FractionalIdeal.finprod_heightOneSpectrum_factorization' E
      (Units.ne_zero (FiniteIdeleGroup.fractionalIdeal x)))
    apply finprod_congr
    intro w
    have hc : 0 ≤ c w := integral_iff_count_nonneg.mp hx w
    rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hc]
    rfl
  · rintro ⟨I, hI⟩
    exact .of_fractionalIdeal hI.symm

private lemma value_field (w : Place E) (b : E) :
    Valued.v (algebraMap E (w.adicCompletion E) b) = w.valuation E b :=
  w.valuedAdicCompletion_eq_valuation' b

private lemma value_int (w : Place E) (a : 𝓞 E) :
    Valued.v (algebraMap (𝓞 E) (w.adicCompletion E) a) = w.intValuation a :=
  (w.valuedAdicCompletion_eq_valuation (K := E) a).trans (w.valuation_of_algebraMap a)

private lemma value_nat (w : Place E) (n : ℕ) :
    Valued.v (n : w.adicCompletion E) = w.intValuation (n : 𝓞 E) := by
  simpa only [map_natCast] using value_int w (n : 𝓞 E)

private lemma value_trans {w : Place E} {a b c d : w.adicCompletion E}
    (h : Valued.v (a - b) ≤ Valued.v d) (h' : Valued.v (b - c) ≤ Valued.v d) :
    Valued.v (a - c) ≤ Valued.v d := by
  simpa only [sub_add_sub_cancel] using Valued.v.map_add_le h h'

private lemma approx_at (w : Place E) (hx : Integral x) (hn : n ≠ 0) :
    ∃ a : 𝓞 E, Valued.v ((x w).val - algebraMap (𝓞 E) (w.adicCompletion E) a) ≤
      Valued.v (n : w.adicCompletion E) := by
  have hv : Valued.v (n : w.adicCompletion E) ≠ 0 := by
    rw [value_nat]
    exact w.intValuation_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  obtain ⟨b, hb⟩ := (w.denseRange_algebraMap E).exists_dist_lt (x w).val
    (norm_pos_iff.mpr (Valued.v.ne_zero_iff.mp hv))
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_iff] at hb
  have hb' : w.valuation E b ≤ 1 := by
    rw [← value_field]
    have ht := hb.le.trans ((value_nat w n).le.trans (w.intValuation_le_one _))
    simpa only [sub_sub_cancel] using Valued.v.map_sub_le (hx.le_one w) ht
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer hb' (Units.mk0 _ hv)
  refine ⟨a, value_trans hb.le ?_⟩
  rw [Valuation.map_sub_swap, IsScalarTower.algebraMap_apply (𝓞 E) E, ← map_sub,
    value_field]
  exact ha.le

/-- CRT over the primes dividing `n`, after approximation in each completion. -/
theorem Integral.exists_representative (hx : Integral x) (hn : n ≠ 0) :
    ∃ a : 𝓞 E, ∀ w : Place E,
      Valued.v ((x w).val - algebraMap (𝓞 E) (w.adicCompletion E) a) ≤
        Valued.v (n : w.adicCompletion E) := by
  let I := Ideal.span {(n : 𝓞 E)}
  let S := {w : Place E | w.asIdeal ∣ I}
  have hn' : (n : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hf : S.Finite := Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hn')
  let : Finite S := hf.to_subtype
  let J (w : S) := w.val.asIdeal ^ multiplicity w.val.asIdeal I
  have cop : Pairwise (Function.onFun IsCoprime J) := fun u v h =>
    u.val.isCoprime_pow_of_ne v.val (mt Subtype.ext h) _ _
  choose a ha using fun w : S => approx_at w.val hx hn
  obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj cop
    (fun w : S => Ideal.Quotient.mk (J w) (a w))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨b, fun w => ?_⟩
  by_cases hw : w ∈ S
  · let v : S := ⟨w, hw⟩
    have he : Ideal.Quotient.mk (J v) b = Ideal.Quotient.mk (J v) (a v) := congrFun hz v
    refine value_trans (ha v) ?_
    rw [← map_sub, value_int, value_nat, w.intValuation_eq_exp_neg_multiplicity hn',
      w.intValuation_le_pow_iff_mem]
    exact Ideal.Quotient.eq.mp he.symm
  · have he : w.intValuation (n : 𝓞 E) = 1 := le_antisymm (w.intValuation_le_one _)
      (not_lt.mp (mt (w.intValuation_lt_one_iff_dvd _).mp hw))
    rw [value_nat, he]
    exact Valued.v.map_sub_le (hx.le_one w) ((value_int w b).le.trans (w.intValuation_le_one _))

/-- Local divisibility at every place detects divisibility of algebraic integers. -/
lemma dvd_of_forall_value_le {a b : 𝓞 E} (hb : b ≠ 0)
    (h : ∀ w : Place E, w.intValuation a ≤ w.intValuation b) : b ∣ a := by
  let i := algebraMap (𝓞 E) E
  have hb' : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr hb
  have hi : ∀ w : Place E, w.valuation E (i a / i b) ≤ 1 := by
    intro w
    rw [map_div₀, div_le_one₀ (lt_of_le_of_ne zero_le ((w.valuation E).ne_zero_iff.mpr hb').symm)]
    simpa only [i, valuation_of_algebraMap] using h w
  obtain ⟨c, hc⟩ := mem_integers_of_valuation_le_one E _ hi
  refine ⟨c, IsFractionRing.injective (𝓞 E) E ?_⟩
  rw [map_mul, hc, mul_div_cancel₀ _ hb']

/-- The reduction of an integral finite idèle in the full order modulo `n`. -/
def residueMod (x : FiniteIdeleGroup E) (n : ℕ) (hx : Integral x) (hn : n ≠ 0) :
    𝓞 E ⧸ Ideal.span {(n : 𝓞 E)} :=
  Ideal.Quotient.mk _ (hx.exists_representative hn).choose

lemma residueMod_eq_iff (hx : Integral x) (hn : n ≠ 0) (a : 𝓞 E) :
    residueMod x n hx hn = Ideal.Quotient.mk _ a ↔ ∀ w : Place E,
      Valued.v ((x w).val - algebraMap (𝓞 E) (w.adicCompletion E) a) ≤
        Valued.v (n : w.adicCompletion E) := by
  let b := (hx.exists_representative hn).choose
  have hb := (hx.exists_representative hn).choose_spec
  change Ideal.Quotient.mk _ b = _ ↔ _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩ w
    refine value_trans (hb w) ?_
    change Valued.v (algebraMap (𝓞 E) _ b - _) ≤ _
    rw [← map_sub, value_int, value_nat, hc, map_mul]
    exact mul_le_of_le_one_right zero_le (w.intValuation_le_one c)
  · intro ha
    apply dvd_of_forall_value_le (Nat.cast_ne_zero.mpr hn)
    intro w
    rw [← value_int, ← value_nat, map_sub]
    exact value_trans ((Valued.v.map_sub_swap _ _).le.trans (hb w)) (ha w)

lemma residueMod_eq_residueMod_iff (hx : Integral x) (hy : Integral y) (hn : n ≠ 0) :
    residueMod x n hx hn = residueMod y n hy hn ↔ ∀ w : Place E,
      Valued.v ((x w).val - (y w).val) ≤ Valued.v (n : w.adicCompletion E) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod y n hy hn)
  have h := (residueMod_eq_iff hy hn a).mp ha.symm
  rw [← ha, residueMod_eq_iff]
  exact ⟨fun h' w => value_trans (h' w) ((Valued.v.map_sub_swap _ _).le.trans (h w)),
    fun h' w => value_trans (h' w) (h w)⟩

lemma residueMod_one (hn : n ≠ 0) : residueMod (1 : FiniteIdeleGroup E) n .one hn = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), residueMod_eq_iff]
  intro w
  rw [map_one]
  change Valued.v ((1 : w.adicCompletion E) - 1) ≤ _
  rw [sub_self, map_zero]
  exact zero_le

lemma residueMod_principal {u : Eˣ} {a : 𝓞 E} (ha : u.val = algebraMap (𝓞 E) E a) (hn : n ≠ 0) :
    residueMod (IdeleGroup.principalIdele E u).2 n (.principal ha) hn = Ideal.Quotient.mk _ a := by
  rw [residueMod_eq_iff]
  intro w
  change Valued.v (algebraMap E (w.adicCompletion E) u.val - _) ≤ _
  rw [ha, ← IsScalarTower.algebraMap_apply, sub_self, map_zero]
  exact zero_le

lemma residueMod_mul (hx : Integral x) (hy : Integral y) (hn : n ≠ 0) :
    residueMod (x * y) n (hx.mul hy) hn = residueMod x n hx hn * residueMod y n hy hn := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (residueMod y n hy hn)
  rw [← ha, ← hb, ← map_mul, residueMod_eq_iff]
  intro w
  let i := algebraMap (𝓞 E) (w.adicCompletion E)
  change Valued.v ((x w).val * (y w).val - i (a * b)) ≤ _
  rw [map_mul, show (x w).val * (y w).val - i a * i b =
    ((x w).val - i a) * (y w).val + i a * ((y w).val - i b) by ring]
  apply Valued.v.map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hy.le_one w)).trans ((residueMod_eq_iff hx hn a).mp ha.symm w)
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ((value_int w a).le.trans (w.intValuation_le_one _))).trans
      ((residueMod_eq_iff hy hn b).mp hb.symm w)

lemma residueMod_isUnit (hu : x ∈ FiniteIdeleGroup.integralSubgroup) (hn : n ≠ 0) :
    IsUnit (residueMod x n (.of_mem_integralSubgroup hu) hn) := by
  obtain ⟨hx, hi⟩ := mem_integralSubgroup_iff_integral.mp hu
  apply IsUnit.of_mul_eq_one (residueMod _ _ hi hn)
  rw [← residueMod_mul hx hi hn]
  simpa only [mul_inv_cancel] using residueMod_one (E := E) hn

lemma residueMod_factor (hx : Integral x) (hn : n ≠ 0) (hmn : m ∣ n) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast hmn))
      (residueMod x n hx hn) = residueMod x m hx (ne_zero_of_dvd_ne_zero hn hmn) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  rw [← ha, Ideal.Quotient.factor_mk, eq_comm, residueMod_eq_iff]
  intro w
  apply ((residueMod_eq_iff hx hn a).mp ha.symm w).trans
  obtain ⟨k, rfl⟩ := hmn
  rw [value_nat, value_nat, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right zero_le (w.intValuation_le_one _)

/-- The monoid on which all reductions are defined. Its invertible elements
are exactly the members of Nyll's `FiniteIdeleGroup.integralSubgroup`. -/
def integralIdeles (E : Type) [Field E] [NumberField E] : Submonoid (FiniteIdeleGroup E) where
  carrier := {x | Integral x}
  one_mem' := Integral.one
  mul_mem' := Integral.mul

def residueModHom (E : Type) [Field E] [NumberField E] (hn : n ≠ 0) :
    integralIdeles E →* 𝓞 E ⧸ Ideal.span {(n : 𝓞 E)} where
  toFun x := residueMod x.val n x.property hn
  map_one' := residueMod_one hn
  map_mul' x y := residueMod_mul x.property y.property hn

private lemma value_nat_lt_one_iff (w : Place E) (n : ℕ) :
    Valued.v (n : w.adicCompletion E) < 1 ↔ residueChar w ∣ n := by
  rw [value_nat, intValuation_lt_one_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero_iff _ (ringChar _) n

/-- Components away from `n` play no role at level `n`. -/
lemma residueMod_eq_of_eq_on_support (hx : Integral x) (hy : Integral y) (hn : n ≠ 0)
    (h : ∀ w : Place E, residueChar w ∣ n → x w = y w) :
    residueMod x n hx hn = residueMod y n hy hn := by
  rw [residueMod_eq_residueMod_iff]
  intro w
  by_cases hw : residueChar w ∣ n
  · rw [h w hw, sub_self, map_zero]
    exact zero_le
  exact (Valued.v.map_sub_le (hx.le_one w) (hy.le_one w)).trans
    (not_lt.mp (mt (value_nat_lt_one_iff w n).mp hw))

lemma residueMod_eq_one_of_supported (hx : Integral x) (hn : n ≠ 0) {p : ℕ}
    (hs : ∀ w : Place E, residueChar w ≠ p → x w = 1) (hc : n.Coprime p) :
    residueMod x n hx hn = 1 := by
  refine (residueMod_eq_of_eq_on_support hx .one hn fun w hw => hs w ?_).trans (residueMod_one hn)
  intro h
  rw [← h] at hc
  exact (residueChar_prime w).coprime_iff_not_dvd.mp hc.symm hw

lemma residueMod_finitePlaceIdele (v : Place E) {u : (v.adicCompletion E)ˣ}
    (hu : u.val ∈ v.adicCompletionIntegers E) (hn : n ≠ 0) (hc : n.Coprime (residueChar v)) :
    residueMod (IdeleGroup.finitePlaceIdele v u).2 n (.finitePlaceIdele v hu) hn = 1 := by
  apply residueMod_eq_one_of_supported _ hn _ hc
  exact fun w h => IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w u
    (mt (congrArg residueChar) h)

/-- Unit modulo `n` means a local unit at precisely the places to be tested. -/
lemma residueMod_isUnit_iff (hx : Integral x) (hn : n ≠ 0) :
    IsUnit (residueMod x n hx hn) ↔
      ∀ w : Place E, residueChar w ∣ n → x w ∈ (w.adicCompletionIntegers E).units := by
  constructor
  · intro h w hw
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
    have hlt := (value_nat_lt_one_iff w n).mpr hw
    have hI : Ideal.span {(n : 𝓞 E)} ≤ w.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem, ← intValuation_lt_one_iff_mem, ← value_nat]
      exact hlt
    have hu := h.map (Ideal.Quotient.factor hI)
    rw [← ha, Ideal.Quotient.factor_mk] at hu
    have hv : Valued.v (algebraMap (𝓞 E) (w.adicCompletion E) a) = 1 := by
      rw [value_int, intValuation_eq_one_iff, ← Ideal.Quotient.eq_zero_iff_mem]
      exact hu.ne_zero
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one]
    refine (Valued.v.map_eq_of_sub_lt ?_).trans hv
    rw [hv]
    exact ((residueMod_eq_iff hx hn a).mp ha.symm w).trans_lt hlt
  · intro h
    let f (w : Place E) : (w.adicCompletion E)ˣ := if residueChar w ∣ n then (x w)⁻¹ else 1
    have hf (w : Place E) : f w ∈ (w.adicCompletionIntegers E).units := by
      unfold f
      split
      · exact Subgroup.inv_mem _ (h w ‹_›)
      · exact Subgroup.one_mem _
    let y : FiniteIdeleGroup E := ⟨f, Filter.Eventually.of_forall hf⟩
    have hy : Integral y := .of_mem_integralSubgroup
      ((FiniteIdeleGroup.mem_integralSubgroup_iff y).mpr hf)
    apply IsUnit.of_mul_eq_one (residueMod y n hy hn)
    rw [← residueMod_mul]
    refine (residueMod_eq_of_eq_on_support (hx.mul hy) .one hn ?_).trans (residueMod_one hn)
    intro w hw
    change x w * f w = 1
    rw [show f w = (x w)⁻¹ from ite_eq_left hw, mul_inv_cancel]

lemma mem_integralSubgroup_iff_isUnit_residueMod (hx : Integral x) :
    x ∈ FiniteIdeleGroup.integralSubgroup ↔ ∀ (n : ℕ) (hn : n ≠ 0), IsUnit (residueMod x n hx hn) := by
  refine ⟨fun hu _ hn => residueMod_isUnit hu hn, fun h => ?_⟩
  apply (FiniteIdeleGroup.mem_integralSubgroup_iff x).mpr
  intro w
  have hp := (residueChar_prime w).ne_zero
  exact (residueMod_isUnit_iff hx hp).mp (h _ hp) w dvd_rfl

/-- The tower of rational prime powers separates components even in the ramified case. -/
lemma component_eq_of_residueMod_pow (hx : Integral x) (hy : Integral y) (w : Place E)
    (h : ∀ k : ℕ, residueMod x (residueChar w ^ k) hx (pow_ne_zero _ (residueChar_prime w).ne_zero) =
      residueMod y (residueChar w ^ k) hy (pow_ne_zero _ (residueChar_prime w).ne_zero)) :
    x w = y w := by
  apply Units.ext
  apply sub_eq_zero.mp
  by_contra hd
  obtain ⟨k, hk⟩ := exists_pow_lt₀ ((value_nat_lt_one_iff w _).mpr dvd_rfl)
    (Units.mk0 _ (Valued.v.ne_zero_iff.mpr hd))
  have he := (residueMod_eq_residueMod_iff hx hy _).mp (h k) w
  rw [Nat.cast_pow, map_pow] at he
  exact hk.not_ge he

theorem eq_of_residueMod_eq (hx : Integral x) (hy : Integral y)
    (h : ∀ (n : ℕ) (hn : n ≠ 0), residueMod x n hx hn = residueMod y n hy hn) : x = y :=
  RestrictedProduct.ext _ _ fun w => component_eq_of_residueMod_pow hx hy w fun _ => h _ _

theorem residueMod_eq_coprime_iff (hx : Integral x) (hy : Integral y) (d : ℕ) :
    (∀ (n : ℕ) (hn : n ≠ 0), n.Coprime d → residueMod x n hx hn = residueMod y n hy hn) ↔
      ∀ w : Place E, ¬ residueChar w ∣ d → x w = y w := by
  constructor
  · intro h w hw
    exact component_eq_of_residueMod_pow hx hy w fun k =>
      h _ _ (((residueChar_prime w).coprime_iff_not_dvd.mpr hw).pow_left k)
  · intro h n hn hc
    exact residueMod_eq_of_eq_on_support hx hy hn fun w hw =>
      h w ((residueChar_prime w).coprime_iff_not_dvd.mp (hc.of_dvd_left hw))

theorem residueMod_eq_away_iff (hx : Integral x) (hy : Integral y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    (∀ (n : ℕ) (hn : n ≠ 0), (∀ p ∈ S, ¬ p ∣ n) → residueMod x n hx hn = residueMod y n hy hn) ↔
      ∀ w : Place E, residueChar w ∉ S → x w = y w := by
  constructor
  · intro h w hw
    apply component_eq_of_residueMod_pow hx hy w
    intro k
    refine h _ _ fun p hp hd => hw ?_
    have he := (Nat.prime_dvd_prime_iff_eq (hS p hp) (residueChar_prime w)).mp
      ((hS p hp).dvd_of_dvd_pow hd)
    exact he ▸ hp
  · intro h n hn hs
    exact residueMod_eq_of_eq_on_support hx hy hn fun w hw => h w (fun hm => hs _ hm hw)

section Action
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (𝓞 E) M] [Module (𝓞 E) N]
  {P Q : M}

/-- The monoid representation on the whole `n`-torsion submodule. -/
def residueEnd (E : Type) (M : Type*) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M]
    (hn : n ≠ 0) : integralIdeles E →* Module.End (𝓞 E) (Submodule.torsionBy (𝓞 E) M (n : 𝓞 E)) where
  toFun x := {
    toFun P := residueModHom E hn x • P
    map_add' _ _ := smul_add _ _ _
    map_smul' a P := by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (residueModHom E hn x)
      rw [← hb, Submodule.torsionBy.mk_ideal_smul, Submodule.torsionBy.mk_ideal_smul]
      exact smul_comm b a P
  }
  map_one' := by
    ext1 P
    change residueModHom E hn 1 • P = P
    rw [map_one, one_smul]
  map_mul' x y := by
    ext1 P
    change residueModHom E hn (x * y) • P = residueModHom E hn x • residueModHom E hn y • P
    rw [map_mul, mul_smul]

/-- Apply an integral finite idèle to a point killed by `n`, using the canonical
quotient action on `n`-torsion. No choice of representative enters this action. -/
def residueAction (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) : M :=
  (residueEnd E M hn ⟨x, hx⟩
    ⟨P, by rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, hP]⟩).val

lemma residueAction_eq_smul (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) {a : 𝓞 E}
    (ha : residueMod x n hx hn = Ideal.Quotient.mk _ a) :
    residueAction hx hn hP = a • P := by
  let z : Submodule.torsionBy (𝓞 E) M (n : 𝓞 E) :=
    ⟨P, by rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, hP]⟩
  change (residueMod x n hx hn • z).val = _
  rw [ha, Submodule.torsionBy.mk_ideal_smul]
  rfl

lemma residueAction_killed (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) :
    n • residueAction hx hn hP = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
  unfold residueAction
  exact Submodule.smul_coe_torsionBy (M := M) (n : 𝓞 E) _

lemma residueAction_one (hn : n ≠ 0) (hP : n • P = 0) :
    residueAction (Integral.one (E := E)) hn hP = P := by
  rw [residueAction_eq_smul _ _ _ ((residueMod_one hn).trans (map_one _).symm), one_smul]

lemma residueAction_mul (hx : Integral x) (hy : Integral y) (hn : n ≠ 0) (hP : n • P = 0) :
    residueAction (hx.mul hy) hn hP =
      residueAction hx hn (residueAction_killed hy hn hP) := by
  let z : Submodule.torsionBy (𝓞 E) M (n : 𝓞 E) :=
    ⟨P, by rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, hP]⟩
  change (residueEnd E M hn (⟨x, hx⟩ * ⟨y, hy⟩) z).val = _
  rw [map_mul]
  rfl

lemma residueAction_principal {u : Eˣ} {a : 𝓞 E} (ha : u.val = algebraMap (𝓞 E) E a)
    (hn : n ≠ 0) (hP : n • P = 0) :
    residueAction (.principal ha) hn hP = a • P :=
  residueAction_eq_smul _ _ _ (residueMod_principal ha hn)

lemma residueAction_map (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) (f : M →ₗ[𝓞 E] N) :
    f (residueAction hx hn hP) =
      residueAction hx hn (show n • f P = 0 by rw [← map_nsmul, hP, map_zero]) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  rw [residueAction_eq_smul _ _ _ ha.symm, residueAction_eq_smul _ _ _ ha.symm, map_smul]

lemma residueAction_smul (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) (a : 𝓞 E) :
    residueAction hx hn (show n • a • P = 0 by rw [smul_comm n a, hP, smul_zero]) =
      a • residueAction hx hn hP := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  rw [residueAction_eq_smul _ _ _ hb.symm, residueAction_eq_smul _ _ _ hb.symm, smul_comm b a]

lemma residueAction_add (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0) (hQ : n • Q = 0) :
    residueAction hx hn (show n • (P + Q) = 0 by rw [smul_add, hP, hQ, add_zero]) =
      residueAction hx hn hP + residueAction hx hn hQ := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  simp only [residueAction_eq_smul hx hn _ ha.symm, smul_add]

/-- A representative at any multiple of a killing level gives the same action. -/
lemma residueAction_eq_smul_of_dvd (hx : Integral x) (hn : n ≠ 0) (hmn : m ∣ n)
    (hP : m • P = 0) {a : 𝓞 E} (ha : residueMod x n hx hn = Ideal.Quotient.mk _ a) :
    residueAction hx (ne_zero_of_dvd_ne_zero hn hmn) hP = a • P := by
  apply residueAction_eq_smul
  rw [← residueMod_factor hx hn hmn, ha, Ideal.Quotient.factor_mk]

/-- Independence of the killing integer; neither level has to divide the other. -/
lemma residueAction_independent (hx : Integral x) (hm : m ≠ 0) (hn : n ≠ 0)
    (hPm : m • P = 0) (hPn : n • P = 0) :
    residueAction hx hm hPm = residueAction hx hn hPn := by
  have hmn := mul_ne_zero hm hn
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x (m * n) hx hmn)
  exact (residueAction_eq_smul_of_dvd hx hmn (dvd_mul_right m n) hPm ha.symm).trans
    (residueAction_eq_smul_of_dvd hx hmn (dvd_mul_left n m) hPn ha.symm).symm

lemma residueAction_eq_of_residueMod_eq (hx : Integral x) (hy : Integral y)
    (hn : n ≠ 0) (hP : n • P = 0) (he : residueMod x n hx hn = residueMod y n hy hn) :
    residueAction hx hn hP = residueAction hy hn hP := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod y n hy hn)
  exact (residueAction_eq_smul hx hn hP (he.trans ha.symm)).trans
    (residueAction_eq_smul hy hn hP ha.symm).symm

/-- One point with annihilator `(n)` detects the entire reduction. -/
lemma residueAction_eq_iff (hx : Integral x) (hy : Integral y) (hn : n ≠ 0) (hP : n • P = 0)
    (ann : ∀ a : 𝓞 E, a • P = 0 ↔ (n : 𝓞 E) ∣ a) :
    residueAction hx hn hP = residueAction hy hn hP ↔ residueMod x n hx hn = residueMod y n hy hn := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (residueMod y n hy hn)
  rw [residueAction_eq_smul hx hn hP ha.symm, residueAction_eq_smul hy hn hP hb.symm,
    ← ha, ← hb, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← ann, sub_smul, sub_eq_zero]

lemma residueAction_eq_of_supported (hx : Integral x) (hn : n ≠ 0) (hP : n • P = 0)
    {p : ℕ} (hs : ∀ w : Place E, residueChar w ≠ p → x w = 1) (hc : n.Coprime p) :
    residueAction hx hn hP = P := by
  rw [residueAction_eq_smul _ _ _ ((residueMod_eq_one_of_supported hx hn hs hc).trans
    (map_one _).symm), one_smul]

lemma residueAction_finitePlaceIdele (v : Place E) {u : (v.adicCompletion E)ˣ}
    (hu : u.val ∈ v.adicCompletionIntegers E) (hn : n ≠ 0) (hP : n • P = 0)
    (hc : n.Coprime (residueChar v)) :
    residueAction (.finitePlaceIdele v hu) hn hP = P := by
  rw [residueAction_eq_smul _ _ _ ((residueMod_finitePlaceIdele v hu hn hc).trans
    (map_one _).symm), one_smul]

end Action

#print axioms residueEnd
#print axioms residueAction_eq_smul
#print axioms residueAction_mul
#print axioms residueAction_principal
#print axioms residueAction_map
#print axioms residueAction_smul
#print axioms residueAction_independent
#print axioms residueAction_eq_iff
#print axioms residueAction_finitePlaceIdele
#print axioms integral_iff_fractionalIdeal_le_one
#print axioms residueMod_finitePlaceIdele
#print axioms mem_integralSubgroup_iff_isUnit_residueMod
#print axioms eq_of_residueMod_eq
#print axioms residueMod_eq_coprime_iff
#print axioms residueMod_eq_away_iff
#print axioms integral_iff_count_nonneg
#print axioms Integral.exists_representative
#print axioms residueMod_eq_iff
#print axioms residueMod_eq_residueMod_iff
#print axioms residueMod_mul
#print axioms residueMod_isUnit
#print axioms residueMod_factor
end TorsionFields.Geometry.CMModel
