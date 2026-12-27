import Universal.Forms

noncomputable section
open Filter Finset Complex
open scoped Classical Topology
namespace TorsionFields.GermTaylor

/- The automorphisms here act only on finite derivative data. In particular we need
neither a topological hypothesis on σ nor an action of σ on a convergent series. -/
structure Aligned (σ : Gal(ℂ/ℚ)) (x y : ℂ) : Prop where
  alg : IsAlgebraic ℚ x
  map : σ x = y

variable {σ : Gal(ℂ/ℚ)} {x y u v : ℂ} {ι : Type}

namespace Aligned

lemma rat (σ : Gal(ℂ/ℚ)) (a : ℚ) : Aligned σ a a :=
  ⟨isAlgebraic_algebraMap a, map_ratCast σ a⟩

lemma nat (σ : Gal(ℂ/ℚ)) (a : ℕ) : Aligned σ a a := by
  simpa using rat σ a

lemma int (σ : Gal(ℂ/ℚ)) (a : ℤ) : Aligned σ a a := by
  simpa using rat σ a

lemma zero (σ : Gal(ℂ/ℚ)) : Aligned σ 0 0 := by simpa using nat σ 0
lemma one (σ : Gal(ℂ/ℚ)) : Aligned σ 1 1 := by simpa using nat σ 1

lemma add (h : Aligned σ x y) (k : Aligned σ u v) : Aligned σ (x + u) (y + v) :=
  ⟨h.alg.add k.alg, by rw [map_add, h.map, k.map]⟩

lemma sub (h : Aligned σ x y) (k : Aligned σ u v) : Aligned σ (x - u) (y - v) :=
  ⟨h.alg.sub k.alg, by rw [map_sub, h.map, k.map]⟩

lemma mul (h : Aligned σ x y) (k : Aligned σ u v) : Aligned σ (x * u) (y * v) :=
  ⟨h.alg.mul k.alg, by rw [map_mul, h.map, k.map]⟩

lemma inv (h : Aligned σ x y) : Aligned σ x⁻¹ y⁻¹ :=
  ⟨h.alg.inv, by rw [map_inv₀, h.map]⟩

lemma div (h : Aligned σ x y) (k : Aligned σ u v) : Aligned σ (x / u) (y / v) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul k.inv

lemma pow (h : Aligned σ x y) (n : ℕ) : Aligned σ (x ^ n) (y ^ n) :=
  ⟨h.alg.pow n, by rw [map_pow, h.map]⟩

lemma sum {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, Aligned σ (f i) (g i)) :
    Aligned σ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero σ
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, Aligned σ (f i) (g i)) :
    Aligned σ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one σ
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Aligned

/-- Coefficientwise transport of all ordinary derivatives, including order zero. -/
structure Jet (σ : Gal(ℂ/ℚ)) (z : ℂ) (f g : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ f z
  right : AnalyticAt ℂ g z
  coeff (n : ℕ) : Aligned σ (iteratedDeriv n f z) (iteratedDeriv n g z)

namespace Jet
variable {z : ℂ} {f g a b : ℂ → ℂ}

lemma const (z : ℂ) (h : Aligned σ x y) : Jet σ z (fun _ => x) (fun _ => y) := by
  refine ⟨analyticAt_const, analyticAt_const, fun n => ?_⟩
  simp only [iteratedDeriv_const]
  split
  · exact h
  · exact Aligned.zero σ

lemma id (h : Aligned σ z z) : Jet σ z (fun t => t) (fun t => t) := by
  refine ⟨analyticAt_id, analyticAt_id, fun n => ?_⟩
  rw [iteratedDeriv_fun_id]
  split
  · exact h
  split
  · exact Aligned.one σ
  · exact Aligned.zero σ

lemma add (h : Jet σ z f g) (k : Jet σ z a b) :
    Jet σ z (fun t => f t + a t) (fun t => g t + b t) := by
  refine ⟨h.left.add k.left, h.right.add k.right, fun n => ?_⟩
  rw [iteratedDeriv_fun_add h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_add h.right.contDiffAt k.right.contDiffAt]
  exact (h.coeff n).add (k.coeff n)

lemma sub (h : Jet σ z f g) (k : Jet σ z a b) :
    Jet σ z (fun t => f t - a t) (fun t => g t - b t) := by
  refine ⟨h.left.sub k.left, h.right.sub k.right, fun n => ?_⟩
  change Aligned σ (iteratedDeriv n (f - a) z) (iteratedDeriv n (g - b) z)
  rw [iteratedDeriv_sub h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_sub h.right.contDiffAt k.right.contDiffAt]
  exact (h.coeff n).sub (k.coeff n)

lemma mul (h : Jet σ z f g) (k : Jet σ z a b) :
    Jet σ z (fun t => f t * a t) (fun t => g t * b t) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, fun n => ?_⟩
  rw [iteratedDeriv_fun_mul h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_mul h.right.contDiffAt k.right.contDiffAt]
  exact Aligned.sum fun i _ => ((Aligned.nat σ _).mul (h.coeff i)).mul (k.coeff (n-i))

lemma div_const (h : Jet σ z f g) (k : Aligned σ x y) :
    Jet σ z (fun t => f t / x) (fun t => g t / y) := by
  simpa only [div_eq_mul_inv] using h.mul (const z k.inv)

lemma pow (h : Jet σ z f g) (m : ℕ) : Jet σ z (fun t => f t ^ m) (fun t => g t ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using const z (Aligned.one σ)
  | succ m ih => simpa only [pow_succ] using ih.mul h

lemma sum {s : Finset ι} {F G : ι → ℂ → ℂ} (h : ∀ i ∈ s, Jet σ z (F i) (G i)) :
    Jet σ z (fun t => ∑ i ∈ s, F i t) (fun t => ∑ i ∈ s, G i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const z (Aligned.zero σ)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {s : Finset ι} {F G : ι → ℂ → ℂ} (h : ∀ i ∈ s, Jet σ z (F i) (G i)) :
    Jet σ z (fun t => ∏ i ∈ s, F i t) (fun t => ∏ i ∈ s, G i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const z (Aligned.one σ)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Jet

/-- First differentiate in w, then differentiate the resulting function of X. -/
structure Mixed (σ : Gal(ℂ/ℚ)) (f g : ℂ → ℂ → ℂ) : Prop where
  left (X : ℂ) : AnalyticAt ℂ (f X) 0
  right (X : ℂ) : AnalyticAt ℂ (g X) 0
  coeff (n : ℕ) : Jet σ 0 (fun X => iteratedDeriv n (f X) 0) (fun X => iteratedDeriv n (g X) 0)

namespace Mixed
variable {f g a b : ℂ → ℂ → ℂ}

lemma const (h : Aligned σ x y) : Mixed σ (fun _ _ => x) (fun _ _ => y) := by
  refine ⟨fun _ => analyticAt_const, fun _ => analyticAt_const, fun n => ?_⟩
  exact Jet.const 0 ((Jet.const 0 h).coeff n)

lemma add (h : Mixed σ f g) (k : Mixed σ a b) :
    Mixed σ (fun X w => f X w + a X w) (fun X w => g X w + b X w) := by
  refine ⟨fun X => (h.left X).add (k.left X), fun X => (h.right X).add (k.right X), fun n => ?_⟩
  simp only [iteratedDeriv_fun_add (h.left _).contDiffAt (k.left _).contDiffAt,
    iteratedDeriv_fun_add (h.right _).contDiffAt (k.right _).contDiffAt]
  exact (h.coeff n).add (k.coeff n)

lemma mul (h : Mixed σ f g) (k : Mixed σ a b) :
    Mixed σ (fun X w => f X w * a X w) (fun X w => g X w * b X w) := by
  refine ⟨fun X => (h.left X).mul (k.left X), fun X => (h.right X).mul (k.right X), fun n => ?_⟩
  simp only [iteratedDeriv_fun_mul (h.left _).contDiffAt (k.left _).contDiffAt,
    iteratedDeriv_fun_mul (h.right _).contDiffAt (k.right _).contDiffAt]
  apply Jet.sum
  exact fun i _ => ((Jet.const 0 (Aligned.nat σ _)).mul (h.coeff i)).mul (k.coeff (n-i))

lemma div_const (h : Mixed σ f g) (k : Aligned σ x y) :
    Mixed σ (fun X w => f X w / x) (fun X w => g X w / y) := by
  simpa only [div_eq_mul_inv] using h.mul (const k.inv)

lemma pow (h : Mixed σ f g) (m : ℕ) : Mixed σ (fun X w => f X w ^ m) (fun X w => g X w ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using const (Aligned.one σ)
  | succ m ih => simpa only [pow_succ] using ih.mul h

lemma sum {s : Finset ι} {F G : ι → ℂ → ℂ → ℂ} (h : ∀ i ∈ s, Mixed σ (F i) (G i)) :
    Mixed σ (fun X w => ∑ i ∈ s, F i X w) (fun X w => ∑ i ∈ s, G i X w) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (Aligned.zero σ)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {s : Finset ι} {F G : ι → ℂ → ℂ → ℂ} (h : ∀ i ∈ s, Mixed σ (F i) (G i)) :
    Mixed σ (fun X w => ∏ i ∈ s, F i X w) (fun X w => ∏ i ∈ s, G i X w) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (Aligned.one σ)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Mixed
end TorsionFields.GermTaylor
