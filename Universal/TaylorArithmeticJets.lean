import Universal.GermTaylorBlocks

/-! Finite Leibniz arithmetic. The first index of a two-variable table is the
order in w, the second the order in X. Entries are *unnormalized* so both
products can be computed without division. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace TorsionFields.Taylor

variable {R ι : Type} [CommRing R]

def const (a : R) (n : ℕ) : R := if n = 0 then a else 0

def scale (a : R) (u : ℕ → R) (n : ℕ) : R := a * u n

def mul (u v : ℕ → R) (n : ℕ) : R :=
  ∑ r ∈ range (n+1), (n.choose r : R) * u r * v (n-r)

def power (u : ℕ → R) : ℕ → ℕ → R
  | 0 => const 1
  | n+1 => mul (power u n) u

def const₂ (a : R) (n : ℕ) : ℕ → R := const (const a n)

def scale₂ (a : R) (u : ℕ → ℕ → R) (n : ℕ) : ℕ → R := scale a (u n)

def mul₂ (u v : ℕ → ℕ → R) (n : ℕ) : ℕ → R :=
  ∑ r ∈ range (n+1), mul (scale (n.choose r : R) (u r)) (v (n-r))

def power₂ (u : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0 => const₂ 1
  | n+1 => mul₂ (power₂ u n) u

/-- Use a fixed order of the finite factors, without choosing an enumeration. -/
def product [LinearOrder ι] {A : Type} (op : A → A → A) (unit : A)
    (s : Finset ι) (u : ι → A) : A :=
  s.sort.foldr (fun i a => op (u i) a) unit

def falling (a : ℚ) (n : ℕ) : ℚ := ∏ r ∈ range n, (a - r)

def binomial [Algebra ℚ R] (a : ℚ) (u : ℕ → R) (n : ℕ) : ℕ → R :=
  scale (algebraMap ℚ R (falling a n)) (power u n)

private lemma sorted_prod [LinearOrder ι] (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, f i = (s.sort.map f).prod := by
  simpa only [sort_toFinset] using List.prod_toFinset f (s.sort_nodup (· ≤ ·))

private lemma falling_eq (a : ℚ) (n : ℕ) : falling a n = n.factorial * Ring.choose a n := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  unfold falling
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

variable [Algebra ℚ R] {e : R →ₐ[ℚ] ℂ} {a : R} {b : ℂ}

/-- Correctness of one arithmetic table under an evaluation of its scalar ring. -/
structure Jet (e : R →ₐ[ℚ] ℂ) (z : ℂ) (u : ℕ → R) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f z
  coeff (n : ℕ) : e (u n) = iteratedDeriv n f z

namespace Jet
variable {z : ℂ} {u v : ℕ → R} {f g : ℂ → ℂ}

lemma constant (h : e a = b) : Jet e z (const a) (fun _ => b) := by
  refine ⟨analyticAt_const, fun n => ?_⟩
  by_cases hn : n = 0 <;> simp [const, iteratedDeriv_const, hn, h]

lemma variable_zero (e : R →ₐ[ℚ] ℂ) :
    Jet e 0 (fun n => if n = 1 then 1 else 0) (fun x => x) := by
  refine ⟨analyticAt_id, fun n => ?_⟩
  rw [iteratedDeriv_fun_id]
  by_cases hn : n = 0 <;> simp [hn]

lemma add (h : Jet e z u f) (k : Jet e z v g) : Jet e z (u + v) (fun t => f t + g t) := by
  refine ⟨h.analytic.add k.analytic, fun n => ?_⟩
  rw [Pi.add_apply, map_add, h.coeff, k.coeff,
    iteratedDeriv_fun_add h.analytic.contDiffAt k.analytic.contDiffAt]

lemma sub (h : Jet e z u f) (k : Jet e z v g) : Jet e z (u - v) (fun t => f t - g t) := by
  refine ⟨h.analytic.sub k.analytic, fun n => ?_⟩
  change e ((u - v) n) = iteratedDeriv n (f - g) z
  rw [Pi.sub_apply, map_sub, h.coeff, k.coeff,
    iteratedDeriv_sub h.analytic.contDiffAt k.analytic.contDiffAt]

lemma scaled (h : Jet e z u f) (ha : e a = b) : Jet e z (scale a u) (fun t => b * f t) := by
  refine ⟨analyticAt_const.mul h.analytic, fun n => ?_⟩
  rw [scale, map_mul, ha, h.coeff, iteratedDeriv_const_mul_field]

lemma times (h : Jet e z u f) (k : Jet e z v g) : Jet e z (mul u v) (fun t => f t * g t) := by
  refine ⟨h.analytic.mul k.analytic, fun n => ?_⟩
  simp only [mul, map_sum, map_mul, map_natCast, h.coeff, k.coeff,
    iteratedDeriv_fun_mul h.analytic.contDiffAt k.analytic.contDiffAt]

lemma pow (h : Jet e z u f) (m : ℕ) : Jet e z (power u m) (fun t => f t ^ m) := by
  induction m with
  | zero => simpa only [power, pow_zero] using constant (z := z) (map_one e)
  | succ m ih => simpa only [power, pow_succ] using ih.times h

lemma sum {s : Finset ι} {U : ι → ℕ → R} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Jet e z (U i) (F i)) :
    Jet e z (∑ i ∈ s, U i) (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show const (0 : R) = 0 by ext; simp [const]] using constant (z := z) (map_zero e)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod [LinearOrder ι] (s : Finset ι) {U : ι → ℕ → R} {F : ι → ℂ → ℂ}
    (h : ∀ i, Jet e z (U i) (F i)) :
    Jet e z (product mul (const 1) s U) (fun t => ∏ i ∈ s, F i t) := by
  simp only [product, sorted_prod s]
  generalize s.sort = l
  induction l with
  | nil => simpa using constant (z := z) (map_one e)
  | cons i l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons] using (h i).times ih

end Jet

/-- A table of w derivatives, each represented by its X table. -/
structure Mixed (e : R →ₐ[ℚ] ℂ) (u : ℕ → ℕ → R) (f : ℂ → ℂ → ℂ) : Prop where
  analytic (x : ℂ) : AnalyticAt ℂ (f x) 0
  coeff (n : ℕ) : Jet e 0 (u n) (fun x => iteratedDeriv n (f x) 0)

namespace Mixed
variable {u v : ℕ → ℕ → R} {f g : ℂ → ℂ → ℂ}

lemma constant (h : e a = b) : Mixed e (const₂ a) (fun _ _ => b) :=
  ⟨fun _ => analyticAt_const, fun n => Jet.constant ((Jet.constant (z := 0) h).coeff n)⟩

lemma add (h : Mixed e u f) (k : Mixed e v g) : Mixed e (u + v) (fun x w => f x w + g x w) := by
  refine ⟨fun x => (h.analytic x).add (k.analytic x), fun n => ?_⟩
  simp only [Pi.add_apply, iteratedDeriv_fun_add (h.analytic _).contDiffAt (k.analytic _).contDiffAt]
  exact (h.coeff n).add (k.coeff n)

lemma scaled (h : Mixed e u f) (ha : e a = b) : Mixed e (scale₂ a u) (fun x w => b * f x w) := by
  refine ⟨fun x => analyticAt_const.mul (h.analytic x), fun n => ?_⟩
  simp only [iteratedDeriv_const_mul_field]
  exact (h.coeff n).scaled ha

lemma times (h : Mixed e u f) (k : Mixed e v g) : Mixed e (mul₂ u v) (fun x w => f x w * g x w) := by
  refine ⟨fun x => (h.analytic x).mul (k.analytic x), fun n => ?_⟩
  simp only [mul₂, iteratedDeriv_fun_mul (h.analytic _).contDiffAt (k.analytic _).contDiffAt]
  apply Jet.sum
  exact fun r _ => ((h.coeff r).scaled (map_natCast e _)).times (k.coeff (n-r))

lemma pow (h : Mixed e u f) (m : ℕ) : Mixed e (power₂ u m) (fun x w => f x w ^ m) := by
  induction m with
  | zero => simpa only [power₂, pow_zero] using constant (map_one e)
  | succ m ih => simpa only [power₂, pow_succ] using ih.times h

lemma sum {s : Finset ι} {U : ι → ℕ → ℕ → R} {F : ι → ℂ → ℂ → ℂ}
    (h : ∀ i ∈ s, Mixed e (U i) (F i)) :
    Mixed e (∑ i ∈ s, U i) (fun x w => ∑ i ∈ s, F i x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show const₂ (0 : R) = 0 by ext; simp [const₂, const]] using constant (map_zero e)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod [LinearOrder ι] (s : Finset ι) {U : ι → ℕ → ℕ → R} {F : ι → ℂ → ℂ → ℂ}
    (h : ∀ i, Mixed e (U i) (F i)) :
    Mixed e (product mul₂ (const₂ 1) s U) (fun x w => ∏ i ∈ s, F i x w) := by
  simp only [product, sorted_prod s]
  generalize s.sort = l
  induction l with
  | nil => simpa using constant (map_one e)
  | cons i l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons] using (h i).times ih

lemma of_binomial {c : ℂ → ℂ} {d : ℕ → R} (a : ℚ) (h : Jet e 0 d c)
    (hf : ∀ x, f x =ᶠ[𝓝 0] fun w => (1 + c x * w) ^ (a : ℂ)) : Mixed e (binomial a d) f := by
  have ha (b : ℂ) : AnalyticAt ℂ (fun w : ℂ => (1 + b * w) ^ (a : ℂ)) 0 :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (by simp)
  refine ⟨fun x => (ha _).congr (hf x).symm, fun n => ?_⟩
  simp only [(hf _).iteratedDeriv_eq n, GermTaylor.binomial_deriv]
  apply (h.pow n).scaled
  rw [e.commutes, falling_eq, eq_ratCast]

end Mixed
end TorsionFields.Taylor
