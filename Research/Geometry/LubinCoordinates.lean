import Research.Ordinary
import Research.Geometry.LinearizedJetsCore
import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral conjugacy of split Frobenius lifts. The product normal form lets us
solve one scalar recursion at a time, even when neither lift is a product. -/
noncomputable section
namespace TorsionFields.Geometry.LubinCoordinates
open MvPowerSeries Rigidity.Chart

variable {p : ℕ} [hp : Fact p.Prime] {ι κ : Type*}

/-- The Lubin–Tate polynomial acting on a series, also used to express its iterates. -/
def act (a : ℤ_[p]) (x : MvPowerSeries ι ℤ_[p]) := x ^ p + ((p : ℤ_[p]) * a) • x

/-- The split normal form, in the original coordinate order. -/
def g (a : ι → ℤ_[p]) (i : ι) : MvPowerSeries ι ℤ_[p] := act (a i) (X i)

lemma act_constant (a : ℤ_[p]) {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) :
    constantCoeff (act a x) = 0 := by
  simp [act, constantCoeff_smul, hx, zero_pow hp.out.ne_zero]

lemma act_subst (a : ℤ_[p]) (x : MvPowerSeries ι ℤ_[p]) {B : ι → MvPowerSeries κ ℤ_[p]}
    (hB : HasSubst B) : (act a x).subst B = act a (x.subst B) := by
  rw [act, subst_add hB, subst_pow hB, subst_smul hB, act]

lemma g_subst (a : ι → ℤ_[p]) {B : ι → MvPowerSeries κ ℤ_[p]} (hB : HasSubst B) (i : ι) :
    (g a i).subst B = act (a i) (B i) := by
  rw [g, act_subst _ _ hB, subst_X hB]

private lemma act_reduction (a : ℤ_[p]) (x : MvPowerSeries ι ℤ_[p]) :
    (act a x).map PadicInt.toZMod = (x.map PadicInt.toZMod) ^ p := by
  rw [act, map_add, map_pow, add_eq_left]
  ext d
  rw [coeff_map, coeff_smul, map_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    zero_mul, map_zero]

private lemma p_dvd_iff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

private lemma solve {a δ r : ℤ_[p]} (ha : IsUnit a) (hδ : (p : ℤ_[p]) ^ 2 ∣ δ)
    (hr : (p : ℤ_[p]) ∣ r) : ∃! b : ℤ_[p], ((p : ℤ_[p]) * a - δ) * b = r := by
  obtain ⟨x, rfl⟩ := hδ
  obtain ⟨y, rfl⟩ := hr
  have hu : IsUnit (a - (p : ℤ_[p]) * x) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    exact (ha.map PadicInt.toZMod).ne_zero
  rw [sq, mul_assoc, ← mul_sub]
  obtain ⟨b, hb⟩ := hu.dvd (a := y)
  refine ⟨b, ?_, ?_⟩
  · dsimp only
    rw [mul_assoc, ← hb]
  · intro z hz
    rw [mul_assoc] at hz
    exact hu.mul_left_cancel ((mul_left_cancel₀ PadicInt.prime_p.ne_zero hz).trans hb)

variable [DecidableEq ι] {a : ι → ℤ_[p]} {F G : ι → MvPowerSeries ι ℤ_[p]}

/-- A lift of the absolute Frobenius with split differential of slope one. -/
structure IsLift (a : ι → ℤ_[p]) (F : ι → MvPowerSeries ι ℤ_[p]) : Prop where
  unit : ∀ i, IsUnit (a i)
  constant : ∀ i, constantCoeff (F i) = 0
  reduction : ∀ i, (F i).map PadicInt.toZMod = X i ^ p
  linear : jacobian F = Matrix.diagonal fun i => (p : ℤ_[p]) * a i

lemma IsLift.of_residue (ha : ∀ i, IsUnit (a i)) (hz : ∀ i, constantCoeff (F i) = 0)
    (hr : ∀ i, (F i).map (IsLocalRing.residue ℤ_[p]) = X i ^ p)
    (hl : jacobian F = Matrix.diagonal fun i => (p : ℤ_[p]) * a i) : IsLift a F := by
  refine ⟨ha, hz, fun i => ?_, hl⟩
  have h := (residue_eq_iff PadicInt.maximalIdeal_eq_span_p (F i) (X i ^ p)).mp
    (by rw [map_pow, map_X, hr])
  rw [← map_X PadicInt.toZMod i, ← map_pow]
  ext d
  simpa only [coeff_map, map_sub, sub_eq_zero] using (p_dvd_iff _).mp (h d)

theorem isLift_g (ha : ∀ i, IsUnit (a i)) : IsLift a (g a) := by
  refine ⟨ha, fun i => act_constant _ (constantCoeff_X i), fun i => ?_, ?_⟩
  · rw [g, act_reduction, map_X]
  ext i j
  have hn : Finsupp.single j 1 ≠ Finsupp.single i p := by
    intro h
    have := congrArg Finsupp.degree h
    simp only [Finsupp.degree_single] at this
    exact hp.out.ne_one this.symm
  rw [jacobian_apply, g, act, map_add, coeff_X_pow, ite_eq_right hn, zero_add, coeff_smul,
    coeff_index_single_X, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

omit [DecidableEq ι] in
private lemma coeff_pow_below {f : MvPowerSeries ι ℤ_[p]} (hf : constantCoeff f = 0)
    (d : ι →₀ ℕ) : coeff d (f ^ p) = coeff d (below d f ^ p) := by
  have hb : constantCoeff (below d f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_below, coeff_zero_eq_constantCoeff_apply,
      hf, ite_self]
  have hdiff : ↑d.degree ≤ (f - below d f).order := by
    apply nat_le_order
    intro e he
    rw [map_sub, coeff_below, ite_eq_left he, sub_self]
  have hs : 1 ≤ (∑ j ∈ Finset.range p, f ^ j * below d f ^ (p - 1 - j)).order := by
    rw [one_le_order_iff_constCoeff_eq_zero, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, map_pow, map_pow, hf, hb]
    by_cases hj : j = 0
    · subst j
      rw [zero_pow (show p - 1 - 0 ≠ 0 from by have := hp.out.two_le; omega), mul_zero]
    · rw [zero_pow hj, zero_mul]
  rw [← sub_eq_zero, ← map_sub, ← (Commute.all f (below d f)).mul_geom_sum₂]
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree)
    ((add_le_add hdiff hs).trans le_order_mul)

variable [Fintype ι]

/-- Scalar extension is used only for the associated-graded formula. -/
private lemma IsLift.initial (hF : IsLift a F) (d : ι →₀ ℕ) (f : MvPowerSeries ι ℤ_[p])
    (hf : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e f = 0) :
    coeff d (f.subst F) = (d.prod fun i n => ((p : ℤ_[p]) * a i) ^ n) * coeff d f := by
  let q := algebraMap ℤ_[p] ℚ_[p]
  have hz (i : ι) : constantCoeff ((F i).map q) = 0 := by
    rw [constantCoeff_map, hF.constant, map_zero]
  have hj : jacobian (fun i => (F i).map q) = Matrix.diagonal (fun i => q (p * a i)) := by
    rw [jacobian_map, hF.linear]
    ext i j
    by_cases h : i = j <;> simp [h]
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  change q _ = q _
  rw [← coeff_map, map_subst (hasSubst_of_constantCoeff_zero hF.constant),
    LinearizedJets.coeff_subst_initial hz hj d _ (by
      intro e he; rw [coeff_map, hf _ he, map_zero])]
  simp only [coeff_map, Finsupp.prod, map_mul, map_prod, map_pow]

private lemma IsLift.obstruction (hF : IsLift a F) (i : ι) (f : MvPowerSeries ι ℤ_[p])
    (d : ι →₀ ℕ) : (p : ℤ_[p]) ∣ coeff d (f.subst F - act (a i) f) := by
  have hφ : frobenius (ZMod p) p = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  rw [p_dvd_iff, ← coeff_map, map_sub, map_subst (hasSubst_of_constantCoeff_zero hF.constant),
    funext hF.reduction, act_reduction, ← substAlgHom_apply (HasSubst.X_pow hp.out.ne_zero),
    ← expand, ← map_frobenius_expand p hp.out.ne_zero, hφ, MvPowerSeries.map_id,
    RingHom.id_apply, sub_self, map_zero]
  exact hp.out.ne_zero

private lemma IsLift.coeff_iff (hF : IsLift a F) (i : ι) (f : MvPowerSeries ι ℤ_[p])
    (hf : constantCoeff f = 0) (d : ι →₀ ℕ) :
    coeff d (act (a i) f) = coeff d (f.subst F) ↔
    ((p : ℤ_[p]) * a i - d.prod fun j n => ((p : ℤ_[p]) * a j) ^ n) * coeff d f =
      coeff d ((below d f).subst F - act (a i) (below d f)) := by
  have h := hF.initial d (f - below d f) (by
    intro e he; rw [map_sub, coeff_below, ite_eq_left he, sub_self])
  rw [subst_sub (hasSubst_of_constantCoeff_zero hF.constant), map_sub, map_sub, coeff_below,
    ite_eq_right (lt_irrefl _), sub_zero] at h
  rw [sub_eq_iff_eq_add.mp h, act, map_add, coeff_smul, coeff_pow_below hf, map_sub,
    act, map_add, coeff_smul, coeff_below, ite_eq_right (lt_irrefl _), mul_zero, add_zero,
    ← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  ring_nf

/-- An integral coordinate with any prescribed diagonal derivative, including zero.
No division in the fraction field enters the recursion. -/
theorem IsLift.existsUnique_coordinate (hF : IsLift a F) (i : ι) (c : ℤ_[p]) :
    ∃! f : MvPowerSeries ι ℤ_[p], constantCoeff f = 0 ∧
      (∀ j, coeff (Finsupp.single j 1) f = if i = j then c else 0) ∧
      act (a i) f = f.subst F := by
  have hdvd (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) :
      (p : ℤ_[p]) ^ 2 ∣ d.prod (fun j n => ((p : ℤ_[p]) * a j) ^ n) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_apply]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _
  let sol (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) (u : MvPowerSeries ι ℤ_[p]) :=
    solve (hF.unit i) (hdvd d hd) (hF.obstruction i u d)
  let step (d : ι →₀ ℕ) (u : MvPowerSeries ι ℤ_[p]) :=
    if hd : 2 ≤ d.degree then (sol d hd u).exists.choose else coeff d (c • X i)
  have high (f : MvPowerSeries ι ℤ_[p]) (hf : constantCoeff f = 0) (d : ι →₀ ℕ)
      (hd : 2 ≤ d.degree) : coeff d (act (a i) f) = coeff d (f.subst F) ↔
        coeff d f = step d (below d f) := by
    rw [hF.coeff_iff i f hf]
    dsimp only [step]
    rw [dite_eq_left hd]
    have hb := (sol d hd (below d f)).exists.choose_spec
    exact ⟨fun h => (sol d hd (below d f)).unique h hb, fun h => h ▸ hb⟩
  apply (existsUnique_congr _).mpr (existsUnique_series step)
  intro f
  constructor
  · rintro ⟨hz, hl, he⟩ d
    rcases (show d.degree = 0 ∨ d.degree = 1 ∨ 2 ≤ d.degree by omega) with hd | hd | hd
    · rw [(Finsupp.degree_eq_zero_iff d).mp hd]
      simp [step, hz]
    · have hmem : d ∈ Set.range (fun j : ι => Finsupp.single j 1) := by
        rw [Finsupp.range_single_one]; exact hd
      obtain ⟨j, rfl⟩ := hmem
      simp [step, hl, coeff_index_single_X, eq_comm (a := j)]
    · exact (high f hz d hd).mp (congrArg (coeff d) he)
  · intro h
    have hz : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, h]; simp [step]
    have hl (j : ι) : coeff (Finsupp.single j 1) f = if i = j then c else 0 := by
      rw [h]; simp [step, coeff_index_single_X, eq_comm (a := j)]
    refine ⟨hz, hl, ?_⟩
    ext d
    rcases lt_or_ge d.degree 2 with hd | hd
    · have hb : below d f = 0 := by
        ext e
        rw [coeff_below, map_zero]
        split
        · rw [(Finsupp.degree_eq_zero_iff e).mp (by omega), coeff_zero_eq_constantCoeff_apply, hz]
        · rfl
      rw [hF.coeff_iff i f hz, hb, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hF.constant),
        map_zero, act, zero_pow hp.out.ne_zero, smul_zero, zero_add, sub_zero, map_zero,
        h d, show step d (below d f) = coeff d (c • X i) from dite_eq_right (not_le.mpr hd),
        coeff_smul, coeff_X]
      split
      · subst d; simp [Finsupp.prod_single_index]
      · simp
    · exact (high f hz d hd).mpr (h d)

/-- Unique map to the product with any prescribed diagonal differential. -/
theorem IsLift.existsUnique_to_g (hF : IsLift a F) (c : ι → ℤ_[p]) :
    ∃! H : ι → MvPowerSeries ι ℤ_[p], (∀ i, constantCoeff (H i) = 0) ∧
      jacobian H = Matrix.diagonal c ∧ ∀ i, (g a i).subst H = (H i).subst F := by
  choose H hH using fun i => (hF.existsUnique_coordinate i (c i)).exists
  have hz (i) := (hH i).1
  refine ⟨H, ⟨hz, ?_, ?_⟩, ?_⟩
  · ext i j
    rw [jacobian_apply, Matrix.diagonal_apply, (hH i).2.1]
  · intro i
    rw [g_subst a (hasSubst_of_constantCoeff_zero hz), (hH i).2.2]
  · rintro L ⟨hl, hj, he⟩
    funext i
    apply (hF.existsUnique_coordinate i (c i)).unique _ (hH i)
    refine ⟨hl i, fun j => ?_, ?_⟩
    · rw [← jacobian_apply, hj, Matrix.diagonal_apply]
    · rw [← g_subst a (hasSubst_of_constantCoeff_zero hl), he]

/-- Integral strict conjugacy and its two-sided integral inverse. -/
theorem IsLift.exists_conjugacy (hF : IsLift a F) :
    ∃ H K : ι → MvPowerSeries ι ℤ_[p], (∀ i, constantCoeff (H i) = 0) ∧
      jacobian H = 1 ∧ (∀ i, (g a i).subst H = (H i).subst F) ∧
      (∀ i, constantCoeff (K i) = 0) ∧ jacobian K = 1 ∧
      (∀ i, (F i).subst K = (K i).subst (g a)) ∧
      (∀ i, (H i).subst K = X i) ∧ (∀ i, (K i).subst H = X i) := by
  obtain ⟨H, hz, hj, he⟩ := (hF.existsUnique_to_g (fun _ => 1)).exists
  rw [Matrix.diagonal_one] at hj
  have ht : Tangent 1 H := (tangent_iff_jacobian hz).mpr (by rw [hj, one_smul])
  obtain ⟨K, hk, hr, hl⟩ := ht.exists_inverse
  have hs := hasSubst_of_constantCoeff_zero hz
  have hks := hasSubst_of_constantCoeff_zero hk
  have hfs := hasSubst_of_constantCoeff_zero hF.constant
  refine ⟨H, K, hz, hj, he, hk, ?_, ?_, hr, hl⟩
  · have h := jacobian_subst hz hk
    rwa [funext hr, jacobian_X, hj, one_mul, eq_comm] at h
  · have h (i) : (H i).subst (fun j => (F j).subst K) = g a i := by
      rw [← subst_comp_subst_apply hfs hks, ← he, subst_comp_subst_apply hs hks,
        funext hr, subst_self, id_eq]
    intro i
    have hfk : HasSubst (fun j => (F j).subst K) := by
      simpa only [substAlgHom_apply] using hfs.comp hks
    rw [← funext h, ← subst_comp_subst_apply hs hfk, hl, subst_X hfk]

omit [DecidableEq ι] in
private lemma compose {U V W H K : ι → MvPowerSeries ι ℤ_[p]}
    (hV : ∀ i, constantCoeff (V i) = 0) (hH : ∀ i, constantCoeff (H i) = 0)
    (hK : ∀ i, constantCoeff (K i) = 0) (hU : ∀ i, constantCoeff (U i) = 0)
    (e : ∀ i, (V i).subst H = (H i).subst U) (e' : ∀ i, (W i).subst K = (K i).subst V)
    (i : ι) : (W i).subst (fun j => (K j).subst H) = ((K i).subst H).subst U := by
  have hs := hasSubst_of_constantCoeff_zero hH
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hK) hs, e',
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hV) hs, funext e,
    subst_comp_subst_apply hs (hasSubst_of_constantCoeff_zero hU)]

/-- Integral intertwining for two arbitrary lifts with the same split differential.
The prescribed entries need not be units, distinct or nonzero. -/
theorem IsLift.existsUnique_intertwiner (hF : IsLift a F) (hG : IsLift a G) (c : ι → ℤ_[p]) :
    ∃! H : ι → MvPowerSeries ι ℤ_[p], (∀ i, constantCoeff (H i) = 0) ∧
      jacobian H = Matrix.diagonal c ∧ ∀ i, (G i).subst H = (H i).subst F := by
  obtain ⟨U, V, hu, ju, eu, hv, jv, ev, -, hVU⟩ := hG.exists_conjugacy
  obtain ⟨B, hb, jb, eb⟩ := (hF.existsUnique_to_g c).exists
  have hs := hasSubst_of_constantCoeff_zero hb
  refine ⟨fun i => (V i).subst B, ⟨fun i => constantCoeff_subst_eq_zero hs hb (hv i), ?_,
    compose (isLift_g hF.unit).constant hb hv hF.constant eb ev⟩, ?_⟩
  · rw [jacobian_subst hv hb, jv, jb, one_mul]
  · rintro H ⟨hz, hj, he⟩
    have hh := hasSubst_of_constantCoeff_zero hz
    have h : (fun i => (U i).subst H) = B := by
      apply (hF.existsUnique_to_g c).unique _ ⟨hb, jb, eb⟩
      refine ⟨fun i => constantCoeff_subst_eq_zero hh hz (hu i), ?_,
        compose hG.constant hz hu hF.constant he eu⟩
      rw [jacobian_subst hu hz, ju, hj, one_mul]
    funext i
    rw [← h, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu) hh, hVU, subst_X hh]

#print axioms IsLift.of_residue
#print axioms isLift_g
#print axioms IsLift.existsUnique_coordinate
#print axioms IsLift.existsUnique_to_g
#print axioms IsLift.exists_conjugacy
#print axioms IsLift.existsUnique_intertwiner
end TorsionFields.Geometry.LubinCoordinates
