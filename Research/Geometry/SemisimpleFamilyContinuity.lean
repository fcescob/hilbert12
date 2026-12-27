import Research.Geometry.SemisimpleFamilyCharacters
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.GroupWithZero

/-! Characters as matrix coefficients, including on fractional returns. -/
noncomputable section
namespace TorsionFields.Geometry.SemisimpleFamily
open Module Module.End Filter Topology
open scoped Classical Matrix

variable {n D E L : Type*} [Field D] [Field E] [Field L] [Fintype n]

/-- A fixed linear combination of the entries of one matrix row. -/
def entry (v : n → E) (k : n) : Matrix n n E →ₗ[E] E where
  toFun T := (T *ᵥ v) k
  map_add' X Y := by rw [Matrix.add_mulVec, Pi.add_apply]
  map_smul' c X := by rw [Matrix.smul_mulVec, Pi.smul_apply]; rfl

lemma continuous_entry [TopologicalSpace E] [ContinuousAdd E] [ContinuousMul E]
    (v : n → E) (k : n) : Continuous (entry v k) :=
  (continuous_apply k).comp (continuous_id.matrix_mulVec (continuous_const (y := v)))

lemma continuousAt_entry_ratio [TopologicalSpace E] [ContinuousAdd E] [ContinuousMul E]
    [ContinuousInv₀ E] (v w : n → E) (k : n) {T : Matrix n n E} (h : entry v k T ≠ 0) :
    ContinuousAt (fun X => entry w k X / entry v k X) T :=
  (continuous_entry w k).continuousAt.div₀ (continuous_entry v k).continuousAt h

variable [DecidableEq n] [Algebra D E]

/-- The same coefficients work at every embedding, without assuming any
topology on the number fields. -/
lemma embedded_entry (σ : E →+* L) (T : Matrix n n D) (v : n → E) (k : n) :
    σ (extend E T v k) = entry (σ ∘ v) k (T.map (σ.comp (algebraMap D E))) :=
  σ.map_mulVec (T.map (algebraMap D E)) v k

variable {A : Type*} (M : A → Matrix n n D) (χ : A → Eˣ)

/-- No group completion is needed: the equation `T * M q = M p` suffices. -/
lemma ratio_eigen {v : n → E} (he : ∀ i, extend E (M i) v = (χ i : E) • v)
    {p q : A} {T : Matrix n n D} (hT : T * M q = M p) :
    extend E T v = ((χ p : E) / (χ q : E)) • v := by
  apply (smul_right_inj (χ q).ne_zero).mp
  rw [← map_smul, ← he, ← mul_apply, ← map_mul, hT, he, smul_smul, mul_div_cancel₀ _ (χ q).ne_zero]

/-- Evaluate the difference of the additive characters as a quotient of two
linear forms on the ratio matrix, not on its numerator and denominator. -/
lemma ratio_additive (a : A → Multiplicative E) {v w : n → E} {k : n}
    (hv : v k = 1) (hw : w k = 0) (he : ∀ i, extend E (M i) v = (χ i : E) • v)
    (hr : ∀ i j, extend E (M i) (extend E (M j) w - (χ j : E) • w) =
      (χ i : E) • (extend E (M j) w - (χ j : E) • w))
    (ha : ∀ i, (a i).toAdd = extend E (M i) w k / (χ i : E))
    {p q : A} {T : Matrix n n D} (hT : T * M q = M p) :
    (a p).toAdd - (a q).toAdd = extend E T w k / extend E T v k := by
  have h := ratio_eigen M χ (fun i => hr i q) hT
  rw [map_sub, ← mul_apply, ← map_mul, hT, map_smul] at h
  have hk := congrFun h k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw, mul_zero, sub_zero] at hk
  rw [ha, ha, ratio_eigen M χ he hT, Pi.smul_apply, hv, smul_eq_mul, mul_one,
    eq_div_iff (div_ne_zero (χ p).ne_zero (χ q).ne_zero)]
  apply mul_right_cancel₀ (χ q).ne_zero
  rw [mul_assoc, div_mul_cancel₀ _ (χ q).ne_zero, sub_mul, div_mul_cancel₀ _ (χ p).ne_zero,
    div_mul_eq_mul_div, mul_comm _ (χ p : E), ← div_mul_eq_mul_div,
    ← hk, sub_sub_cancel, mul_comm]

section Topology
variable [TopologicalSpace L] [ContinuousAdd L] [ContinuousMul L]
  {X : Type*} {l : Filter X} {R : X → Matrix n n D} (σ : E →+* L)

lemma tendsto_embedded_entry (v : n → E) (k : n)
    (h : Tendsto (fun x => (R x).map (σ.comp (algebraMap D E))) l (𝓝 1)) :
    Tendsto (fun x => σ (extend E (R x) v k)) l (𝓝 (σ (v k))) := by
  have ht := ((continuous_entry (σ ∘ v) k).tendsto 1).comp h
  have h1 : entry (σ ∘ v) k 1 = σ (v k) := congrFun (Matrix.one_mulVec _) k
  rw [h1] at ht
  exact ht.congr (fun x => (embedded_entry σ (R x) v k).symm)

/-- Convergence of matrices to the identity implies convergence of each
multiplicative eigencharacter on the same filter. -/
theorem tendsto_eigen_ratio {v : n → E} (hv : v ≠ 0)
    (he : ∀ i, extend E (M i) v = (χ i : E) • v) {p q : X → A}
    (hR : ∀ x, R x * M (q x) = M (p x))
    (h : Tendsto (fun x => (R x).map (σ.comp (algebraMap D E))) l (𝓝 1)) :
    Tendsto (fun x => σ ((χ (p x) : E) / (χ (q x) : E))) l (𝓝 1) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have ht := (tendsto_embedded_entry σ v k h).div_const (σ (v k))
  rw [div_self ((map_ne_zero σ).mpr hk)] at ht
  refine ht.congr fun x => ?_
  rw [ratio_eigen M χ he (hR x), Pi.smul_apply, smul_eq_mul, map_mul,
    mul_div_cancel_right₀ _ ((map_ne_zero σ).mpr hk)]

/-- Additive convergence needs no boundedness hypothesis on either separate
factor of the ratio. This works in particular for the filter induced by the
principal-unit coordinates at a split prime. -/
theorem tendsto_additive_ratio [ContinuousInv₀ L] (a : A → Multiplicative E)
    {v w : n → E} {k : n} (hv : v k = 1) (hw : w k = 0)
    (he : ∀ i, extend E (M i) v = (χ i : E) • v)
    (hr : ∀ i j, extend E (M i) (extend E (M j) w - (χ j : E) • w) =
      (χ i : E) • (extend E (M j) w - (χ j : E) • w))
    (ha : ∀ i, (a i).toAdd = extend E (M i) w k / (χ i : E)) {p q : X → A}
    (hR : ∀ x, R x * M (q x) = M (p x))
    (h : Tendsto (fun x => (R x).map (σ.comp (algebraMap D E))) l (𝓝 1)) :
    Tendsto (fun x => σ ((a (p x)).toAdd - (a (q x)).toAdd)) l (𝓝 0) := by
  have ht := (tendsto_embedded_entry σ w k h).div (tendsto_embedded_entry σ v k h)
    (by rw [hv, map_one]; exact one_ne_zero)
  rw [hw, map_zero, zero_div] at ht
  refine ht.congr fun x => ?_
  rw [ratio_additive M χ a hv hw he hr ha (hR x), map_div₀]
  rfl

end Topology

#print axioms tendsto_eigen_ratio
#print axioms tendsto_additive_ratio
end TorsionFields.Geometry.SemisimpleFamily
