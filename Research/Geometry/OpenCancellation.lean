import Research.Geometry.Cancellation

/-! Cancellation for finite orbits without properness. The ray level for a point
must also exclude the exceptional primes in its Frobenius comparison. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge Filter IntermediateField
open scoped Classical NumberField IsMulCommutative TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} {u : IdeleGroup K}

lemma eventually_ideleLabel_blockKernel (S : Set (Row K)) (m : Modulus K) :
    ∀ᶠ v : Place ℚ in cofinite, ∀ u ∈ blockKernel S v, ideleLabel m u = 1 := by
  let bad := (ideleModulus m).finitePart.support.image (finitePlaceBelow (K := ℚ))
  filter_upwards [bad.eventually_cofinite_notMem] with v hv u hu
  apply ideleLabel_of_congruent
  rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff, hu.2.1]
  refine ⟨Subgroup.one_mem _, mem_finiteCongruence_of_eq_one_on_support hu.1.1 fun w hw => ?_⟩
  exact finite_eq_one_off_block hu w fun he => hv (Finset.mem_image.mpr ⟨w, hw, he⟩)

namespace Model
variable [Algebra K ℂ] (Y : Model K) {P : Y.Pt ℂ} {m : Modulus K}

/-- A level above an arbitrary prescribed modulus works for all prime-to-level
ideals simultaneously. No congruence on the noninvertible tail is asserted. -/
theorem exists_act_away_finiteOrbit (hd : Y.Defined P) (ho : Y.FiniteOrbit P) (m : Modulus K) :
    ∃ r : Modulus K, m.Divides r ∧ ∀ a : PrimeTo r, ∀ t : IdeleGroup K,
      idealClass r a = ideleLabel r t → ∀ σ : Gal(ℂ/K), σ.restrictNormal (KAb K) = recK K t →
        Y.act (awayId a) P = Y.change σ.toAlgHom P := by
  let E := Y.pointField P
  have : FiniteDimensional K E := (Y.defined_iff _).mp hd
  have : NumberField E := NumberField.of_module_finite K E
  have : IsAbelianGalois K E := Y.finiteOrbit_abelian P hd ho
  obtain ⟨Q, hQ⟩ := Y.descends_pointField P
  have hfin : Y.FiniteOrbit (Y.change E.val Q) := by rwa [hQ]
  have bad : {v : Place K | ¬Y.Compares Q v}.Finite :=
    Y.eventually_compares Q ((Y.finite_orbit_change E.val Q).mp hfin)
  obtain ⟨f, hf⟩ := Ray.cofinal E
  let d := ∏ v ∈ bad.toFinset, v.asIdeal
  have hd' : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot
  let l : Modulus K := ⟨f.finite * d, mul_ne_zero f.finite_ne_bot hd', f.realPlaces⟩
  let r := m.lcm l
  have hl : l.Divides r := m.divides_lcm_right l
  have hf' : f.Divides r := ⟨hl.1.trans Ideal.mul_le_left, hl.2⟩
  have hle : E ≤ ray r := hf.trans ((cft K).rayField_mono_verified hf')
  have hc (v : Place K) (hv : ¬r.finite ≤ v.asIdeal) : Y.Compares Q v := by
    by_contra hn
    have hmem : v ∈ bad.toFinset := bad.mem_toFinset.mpr hn
    exact hv (hl.1.trans (Ideal.mul_le_right.trans
      (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun w : Place K => w.asIdeal) hmem))))
  refine ⟨r, m.divides_lcm_left l, fun a t ha σ hσ => ?_⟩
  obtain ⟨M⟩ := movingIdeals_nonempty t
  obtain ⟨n, he, b, hb, hb'⟩ := ((Y.eventually_act M σ hσ hd ho).and (M.eventually_label r)).exists
  rw [hb] at he
  refine Eq.trans ?_ he
  rw [← hQ, ← Y.change_act, ← Y.change_act, Y.act_away_of_compares E hle Q hc a,
    Y.act_away_of_compares E hle Q hc b, ha, hb']

/-- The level in the cancellation hypothesis is fixed. The representing pair
may depend on the finer level needed by the particular finite orbit. -/
theorem fixes_finiteField_of_pairs
    (hm : ∀ a b : PrimeTo m, idealClass m a = idealClass m b →
      KernelRatio S (awayId a) (awayId b) → ∀ P : Y.Pt ℂ, Y.FiniteOrbit P →
        Y.act (awayId a) P = Y.act (awayId b) P)
    (hu : ideleLabel m u = 1)
    (hp : ∀ r : Modulus K, ∃ a b : PrimeTo r, KernelRatio S (awayId a) (awayId b) ∧
      idealClass r a / idealClass r b = ideleLabel r u) : Fixes (recK K u) Y.finiteField := by
  obtain ⟨σ, hσ⟩ := complex_restrict_surjective (KAb K) (recK K u)
  rw [fixes_iff_le _ Y.finiteField_le_KAb]
  apply (Y.fieldOf_le_iff Y.FiniteOrbit _).mpr
  intro P hd ho
  obtain ⟨r, hr, hact⟩ := Y.exists_act_away_finiteOrbit hd ho m
  obtain ⟨a, b, hab, he⟩ := hp r
  have he' : idealClass m (primeToMap hr a) = idealClass m (primeToMap hr b) := by
    rw [← rayClassMap_idealClass, ← rayClassMap_idealClass, ← div_eq_one]
    exact (map_div (rayClassMap hr) (idealClass r a) (idealClass r b)).symm.trans
      ((congrArg (rayClassMap hr) he).trans ((ideleLabel_mono hr u).trans hu))
  have h : Y.act (awayId a) P = Y.act (awayId b) P := hm _ _ he' hab P ho
  let t := idealIdele K (awayId b)
  obtain ⟨τ, hτ⟩ := complex_restrict_surjective (KAb K) (recK K t)
  have hb : idealClass r b = ideleLabel r t := (ideleLabel_idealIdele r b).symm
  have ha : idealClass r a = ideleLabel r (t*u) := by
    rw [mul_comm t u, map_mul, ← hb]
    exact div_eq_iff_eq_mul.mp he
  have hτσ : (τ*σ).restrictNormal (KAb K) = recK K (t*u) := by
    rw [map_mul, ← hτ, ← hσ]
    exact map_mul (AlgEquiv.restrictNormalHom (KAb K)) τ σ
  rw [hact a _ ha _ hτσ, hact b _ hb _ hτ, Y.change_mul] at h
  have hfix := (Y.change_eq_iff σ P).mp (Y.change_injective τ.toAlgHom h)
  have hle := (Y.fieldOf_le_iff _ _).mp Y.finiteField_le_KAb P hd ho
  rw [← fixes_iff_le _ hle, ← hσ]
  exact fun z hz => Subtype.ext ((AlgEquiv.restrictNormalHom_apply _ σ z).trans (hfix z hz))

/-- Uniform bounded exponent on the field of all defined finite-orbit points. -/
theorem Cancels.finiteExponent (h : Y.Cancels S) : ∃ n : ℕ, 0 < n ∧
    ∀ u ∈ localKernel S, recKOn Y.finiteField_le_KAb u ^ n = 1 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn, hp⟩ := exists_uniform_kernel_pairs S m
  refine ⟨n, hn, fun u hu => ?_⟩
  rw [← map_pow, recKOn_eq_one_iff]
  obtain ⟨_, _, _, _, he⟩ := hp u hu m
  refine Y.fixes_finiteField_of_pairs hm he fun r => ?_
  obtain ⟨a, b, hab, he', _⟩ := hp u hu r
  exact ⟨a, b, hab, he'⟩

theorem Cancels.finiteField_blocks (h : Y.Cancels S) (v : Place ℚ) :
    Finite ((blockKernel S v).map (recKOn Y.finiteField_le_KAb)) := by
  obtain ⟨_, hn, hx⟩ := h.finiteExponent Y
  exact blockKernel_finite_map_of_pow_eq_one _ _ _ hn fun x hx' =>
    hx x (blockKernel_le_localKernel S v hx')

theorem Cancels.finiteField_finiteOver_iff (h : Y.Cancels S) (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    FiniteOver Y.finiteField (rowFields S) ↔
    ∀ᶠ v in cofinite, ∀ u ∈ blockKernel S v, Fixes (recK K u) Y.finiteField := by
  rw [finiteOver_rowFields_iff_finite_blockKernel Y.finiteField_le_KAb hS,
    and_iff_right (h.finiteField_blocks Y)]
  refine eventually_congr (Eventually.of_forall fun _ => ?_)
  rw [Subgroup.map_eq_bot_iff]
  exact ⟨fun g u hu => (recKOn_eq_one_iff _ _).mp (g hu),
    fun g u hu => (recKOn_eq_one_iff _ _).mpr (g u hu)⟩

/-- Only the cofinite blocks require unpowered representatives. -/
theorem Cancels.finiteOver_of_pairs (h : Y.Cancels S) (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hp : ∀ᶠ v : Place ℚ in cofinite, ∀ u ∈ blockKernel S v, ∀ r : Modulus K,
      ∃ a b : PrimeTo r, KernelRatio S (awayId a) (awayId b) ∧
        idealClass r a / idealClass r b = ideleLabel r u) : FiniteOver Y.finiteField (rowFields S) := by
  apply (h.finiteField_finiteOver_iff Y hS).mpr
  obtain ⟨m, hm⟩ := h
  filter_upwards [hp, eventually_ideleLabel_blockKernel S m] with v hv he u hu
  exact Y.fixes_finiteField_of_pairs hm (he u hu) (hv u hu)

#print axioms exists_act_away_finiteOrbit
#print axioms fixes_finiteField_of_pairs
#print axioms Cancels.finiteExponent
#print axioms Cancels.finiteField_finiteOver_iff
#print axioms Cancels.finiteOver_of_pairs
end Model
end TorsionFields.Geometry
