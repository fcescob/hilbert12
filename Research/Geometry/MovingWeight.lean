import Research.Geometry.Weights
import Lib.ClassField.Places.ValuationSubrings

/-! Moving ideals for finite unit idèles: convergence of integral row weights
in every completion, and removal of the fixed exponent at one reference place. -/
noncomputable section
namespace TorsionFields.Geometry
open Filter Topology DiagonalKernel TorsionFields.Rigidity.CM
open scoped Classical NumberField

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {u : IdeleGroup K} {S : Set (Row K)} {B : Row K}
  (e : Emb D) (j : Emb K → K →ₐ[ℚ] D) (hj : ∀ τ, e.comp (j τ) = τ)

namespace MovingIdeals
variable (M : MovingIdeals u)

/-- For an idèle of finite units the correction generates the moving ideal itself,
not just the ratio of two moving ideals. -/
theorem principalRatio_one (hu : u ∈ IdeleGroup.integralAtFinitePlaces) (n : Level K) :
    PrincipalRatio (M.a n) 1 (M.α n) := by
  have hn := M.congruent n
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at hn
  have hi : idealIdele K (M.a n) / u / IdeleGroup.principalIdele K (M.α n) ∈
      IdeleGroup.integralAtFinitePlaces := RayClass.finiteCongruenceSubgroup_le_integralSubgroup _ hn.2
  rw [← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker] at hu hi
  rw [map_div, map_div, hu, div_one, IdeleGroup.fractionalIdeal_principalIdele, div_eq_one] at hi
  rw [PrincipalRatio, map_one, div_one]
  exact hi

include hj in
private lemma projection_eq_of_weightNorm {t : IdeleGroup K} (d : Dˣ)
    (h : ∀ v, weightNorm (indicator B) v t = diag v (Units.map e.toMonoidHom d))
    (v : Place ℚ) (w : Above D v) :
    projection v w (localRow j B v t) = algebraMap D (w.val.adicCompletion D) d.val := by
  obtain ⟨a, ha, he⟩ := exists_localRow_eq e j hj h
  have had : a = d := Units.map_injective e.injective ha
  rw [he v, had, projection_tmul_one]

include hj in
/-- The inverse of the normalized moving idèle tends to `u⁻¹`; at any fixed
rational block it eventually equals the principal correction. The projection
therefore works also at ramified places and places dividing the exponent. -/
theorem tendsto_principalWeight (hu : u ∈ localKernel S) (hB : B ∈ S)
    (v : Place ℚ) (w : Above D v) :
    Tendsto (fun n => algebraMap D (w.val.adicCompletion D)
      (principalWeight j (indicator B) (M.α n)).val) atTop (𝓝 1) := by
  let t (n : Level K) : IdeleGroup K :=
    (u.1⁻¹, (IdeleGroup.principalIdele K (M.α n) / idealIdele K (M.a n)).2)
  have ht : Tendsto t atTop (𝓝 u⁻¹) := by
    have h := (M.tendsto_error.mul_const u.2).inv
    simp only [← Prod.snd_mul, div_right_comm _ u, div_mul_cancel, one_mul,
      ← Prod.snd_inv, inv_div] at h
    exact tendsto_const_nhds.prodMk_nhds h
  have h1 : projection v w (localRow j B v u⁻¹) = 1 := by
    have hk := (mem_localKernel.mp ((localKernel S).inv_mem hu)).2 B hB
    simpa only [Units.val_one, map_one] using projection_eq_of_weightNorm e j hj
      (t := u⁻¹) (B := B) 1 (fun r => by rw [hk, map_one, map_one]) v w
  have hp := ((continuous_localRow_projection j B v w).tendsto u⁻¹).comp ht
  rw [h1] at hp
  refine hp.congr' ((M.eventually_component v).mono fun n hn => ?_)
  have hc : component K v (t n) = component K v (IdeleGroup.principalIdele K (M.α n)) := by
    rw [component_eq_of_finite_eq v (u := t n)
      (t := IdeleGroup.principalIdele K (M.α n) / idealIdele K (M.a n)) rfl, map_div, hn, div_one]
  have he : localRow j B v (t n) = localRow j B v (IdeleGroup.principalIdele K (M.α n)) := by
    simp only [localRow, MonoidHom.coe_mk, OneHom.coe_mk, hc]
  change projection v w (localRow j B v (t n)) = _
  rw [he]
  apply projection_eq_of_weightNorm e j hj
  rw [principalWeight_map e j hj]
  exact weightNorm_principal_finite B _ _ rfl

include hj in
/-- Any `p`-adic embedding factors continuously through its induced ordinary
completion. Neither a splitting hypothesis nor support away from `p` is needed. -/
theorem tendsto_principalWeight_padic (hu : u ∈ localKernel S) (hB : B ∈ S)
    {p : ℕ} [Fact p.Prime] (σ : D →+* ℚ_[p]) :
    Tendsto (fun n => σ (principalWeight j (indicator B) (M.α n)).val) atTop (𝓝 1) := by
  let : New.PadicField ℚ_[p] p := .mk
  let w := New.placeOfEmb σ
  have h := M.tendsto_principalWeight e j hj hu hB (finitePlaceBelow (K := ℚ) w) ⟨w, rfl⟩
  have ht := ((New.continuous_placeOfEmbExtension σ).tendsto 1).comp h
  rw [map_one] at ht
  exact ht.congr fun n => New.placeOfEmbExtension_algebraMap σ _

end MovingIdeals

omit [NumberField D] in
/-- A fixed power and two limits at one reference embedding eliminate the entire
root-of-unity ambiguity in the original field, not just in the target. -/
theorem eventually_eq_of_tendsto_pow_eq {I F : Type*} [NormedField F] {l : Filter I}
    {x y : I → Dˣ} {b : ℕ} (hb : 0 < b) (hpow : ∀ᶠ i in l, x i ^ b = y i ^ b)
    (σ : D →+* F) (hx : Tendsto (fun i => σ (x i).val) l (𝓝 1))
    (hy : Tendsto (fun i => σ (y i).val) l (𝓝 1)) : ∀ᶠ i in l, x i = y i := by
  let : NeZero b := ⟨hb.ne'⟩
  have ht := hx.div hy one_ne_zero
  rw [div_one] at ht
  have hall : ∀ᶠ i in l, ∀ ζ : rootsOfUnity b D,
      σ (x i).val / σ (y i).val = σ ζ.val.val → ζ.val = 1 := by
    refine eventually_all.mpr fun ζ => ?_
    by_cases h : 1 = σ ζ.val.val
    · exact Eventually.of_forall fun _ _ => Units.ext (σ.injective (h.symm.trans (map_one σ).symm))
    exact (ht.eventually_ne h).mono fun _ hne he => (hne he).elim
  filter_upwards [hpow, hall] with i hi hz
  have hm : x i / y i ∈ rootsOfUnity b D := by rw [mem_rootsOfUnity, div_pow, hi, div_self']
  apply div_eq_one.mp
  apply hz ⟨_, hm⟩
  rw [Units.val_div_eq_div_val, map_div₀]

namespace IdealCharacter.WeightLaw
variable {θ : IdealCharacter K D} {b : ℕ} {j}
  (h : θ.WeightLaw j b ((b : ℤ) • indicator B)) (M : MovingIdeals u)
  (hdom : ∀ᶠ n in atTop, M.a n ∈ θ.domain)

include h hdom in
lemma eventually_moving_pow_eq (hu : u ∈ IdeleGroup.integralAtFinitePlaces) :
    ∀ᶠ n in atTop, θ.value (M.a n) ^ b = principalWeight j (indicator B) (M.α n) ^ b := by
  filter_upwards [hdom] with n hn
  have hr := h _ hn 1 θ.domain.one_mem _ (M.principalRatio_one hu n)
  rwa [θ.one, div_one, principalWeight_zsmul] at hr

variable (hu : u ∈ localKernel S) (hB : B ∈ S)
include h hdom hj hu hB

/-- The same exponent works for every block of the full local kernel, with no
exceptional residue characteristics. -/
theorem tendsto_moving_pow (v : Place ℚ) (w : Above D v) :
    Tendsto (fun n => algebraMap D (w.val.adicCompletion D) ((θ.value (M.a n)).val ^ b))
      atTop (𝓝 1) := by
  have ht := (M.tendsto_principalWeight e j hj hu hB v w).pow b
  rw [one_pow] at ht
  refine ht.congr' ((h.eventually_moving_pow_eq M hdom hu.1).mono fun n hn => ?_)
  rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hn, Units.val_pow_eq_pow_val]

theorem tendsto_moving_ideal_pow (v : Place ℚ) (w : Above D v) :
    Tendsto (fun n => algebraMap D (w.val.adicCompletion D) (θ.value (M.a n ^ b)).val)
      atTop (𝓝 1) := by
  refine (h.tendsto_moving_pow e hj M hdom hu hB v w).congr' (hdom.mono fun n hn => ?_)
  simp only [θ.pow hn, Units.val_pow_eq_pow_val]

private theorem moving_of_reference {F : Type*} [NormedField F] (hb : 0 < b) (σ : D →+* F)
    (hθ : Tendsto (fun n => σ (θ.value (M.a n)).val) atTop (𝓝 1))
    (hP : Tendsto (fun n => σ (principalWeight j (indicator B) (M.α n)).val) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, θ.value (M.a n) = principalWeight j (indicator B) (M.α n)) ∧
    ∀ v, ∀ w : Above D v, Tendsto (fun n => algebraMap D (w.val.adicCompletion D)
      (θ.value (M.a n)).val) atTop (𝓝 1) := by
  have he := eventually_eq_of_tendsto_pow_eq hb (h.eventually_moving_pow_eq M hdom hu.1) σ hθ hP
  refine ⟨he, fun v w => (M.tendsto_principalWeight e j hj hu hB v w).congr' ?_⟩
  exact he.mono fun _ hn => congrArg (fun z : Dˣ => algebraMap D (w.val.adicCompletion D) z.val) hn.symm

/-- Convergence at just one ordinary completion fixes the global value eventually
and gives unpowered convergence at every ordinary completion. -/
theorem moving_of_tendsto (hb : 0 < b) (w₀ : Place D)
    (hθ : Tendsto (fun n => algebraMap D (w₀.adicCompletion D) (θ.value (M.a n)).val)
      atTop (𝓝 1)) :
    (∀ᶠ n in atTop, θ.value (M.a n) = principalWeight j (indicator B) (M.α n)) ∧
    ∀ v, ∀ w : Above D v, Tendsto (fun n => algebraMap D (w.val.adicCompletion D)
      (θ.value (M.a n)).val) atTop (𝓝 1) :=
  h.moving_of_reference e hj M hdom hu hB hb _ hθ
    (M.tendsto_principalWeight e j hj hu hB (finitePlaceBelow (K := ℚ) w₀) ⟨w₀, rfl⟩)

/-- A single `p`-adic embedding can equally serve as the reference. -/
theorem moving_of_tendsto_padic (hb : 0 < b) {p : ℕ} [Fact p.Prime] (σ : D →+* ℚ_[p])
    (hθ : Tendsto (fun n => σ (θ.value (M.a n)).val) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, θ.value (M.a n) = principalWeight j (indicator B) (M.α n)) ∧
    ∀ v, ∀ w : Above D v, Tendsto (fun n => algebraMap D (w.val.adicCompletion D)
      (θ.value (M.a n)).val) atTop (𝓝 1) :=
  h.moving_of_reference e hj M hdom hu hB hb σ hθ (M.tendsto_principalWeight_padic e j hj hu hB σ)

end IdealCharacter.WeightLaw

#print axioms MovingIdeals.principalRatio_one
#print axioms MovingIdeals.tendsto_principalWeight
#print axioms MovingIdeals.tendsto_principalWeight_padic
#print axioms eventually_eq_of_tendsto_pow_eq
#print axioms IdealCharacter.WeightLaw.eventually_moving_pow_eq
#print axioms IdealCharacter.WeightLaw.tendsto_moving_pow
#print axioms IdealCharacter.WeightLaw.tendsto_moving_ideal_pow
#print axioms IdealCharacter.WeightLaw.moving_of_tendsto
#print axioms IdealCharacter.WeightLaw.moving_of_tendsto_padic
end TorsionFields.Geometry
