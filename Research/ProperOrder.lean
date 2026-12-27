import Mathlib.Algebra.Algebra.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ring

namespace TorsionFields.Rigidity.ProperRealization

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

variable (B) in
/-- Glue the cover and a base point along the fiber over the modulus. -/
def order (m : Ideal A) : Subalgebra A (B × A) :=
  let q := Ideal.Quotient.mkₐ A (m.map (algebraMap A B))
  (q.comp (AlgHom.fst A B A)).equalizer
    ((q.comp (Algebra.ofId A B)).comp (AlgHom.snd A B A))

variable {m p : Ideal A}

theorem mem_order {x : B × A} : x ∈ order B m ↔
    x.1 - algebraMap A B x.2 ∈ m.map (algebraMap A B) :=
  Ideal.Quotient.eq

instance [IsNoetherianRing A] [Module.Finite A B] : Module.Finite A (order B m) :=
  Module.Finite.of_injective (order B m).val.toLinearMap Subtype.val_injective

instance [Module.IsTorsionFree A B] : Module.IsTorsionFree A (order B m) where
  isSMulRegular _ hr _ _ h := Subtype.ext <| Prod.ext
    (Module.IsTorsionFree.isSMulRegular (M := B) hr (congrArg (fun z : order B m ↦ z.1.1) h))
    (hr.left (congrArg (fun z : order B m ↦ z.1.2) h))

theorem flat [IsDedekindDomain A] [Module.IsTorsionFree A B] : Module.Flat A (order B m) :=
  inferInstance

variable (m) in
/-- The extra base point gives an augmentation. -/
def augmentation : order B m →ₐ[A] A := (AlgHom.snd A B A).comp (order B m).val

variable (B m) in
/-- The action at primes in the support of the modulus. -/
def collapse : order B m →ₐ[A] order B m :=
  (Algebra.ofId A (order B m)).comp (augmentation m)

variable (m) in
/-- Every endomorphism over the base preserves the gluing congruence. -/
def act (f : B →ₐ[A] B) : order B m →ₐ[A] order B m :=
  ((f.prodMap (AlgHom.id A A)).comp (order B m).val).codRestrict (order B m) fun x ↦ by
    apply mem_order.mpr
    change f x.1.1 - algebraMap A B x.1.2 ∈ _
    rw [← f.commutes, ← map_sub]
    have h : m.map (algebraMap A B) ≤ (m.map (algebraMap A B)).comap f := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change f (algebraMap A B a) ∈ m.map (algebraMap A B)
      rw [f.commutes]
      exact Ideal.mem_map_of_mem _ ha
    exact h (mem_order.mp x.2)

variable (m p) in
/-- At bad primes the choice of `f` is immaterial. -/
noncomputable def lift (f : B →ₐ[A] B) : order B m →ₐ[A] order B m := by
  classical
  exact if m ≤ p then collapse B m else act m f

theorem lift_bad (h : m ≤ p) (f : B →ₐ[A] B) : lift m p f = collapse B m :=
  ite_eq_left h

theorem lift_good (h : ¬ m ≤ p) (f : B →ₐ[A] B) : lift m p f = act m f :=
  ite_eq_right h

theorem lift_commute (m p p' : Ideal A) {f g : B →ₐ[A] B} (h : Function.Commute f g) :
    Function.Commute (lift m p f) (lift m p' g) := by
  intro x
  by_cases hp : m ≤ p
  · rw [lift_bad hp]
    by_cases hp' : m ≤ p'
    · rw [lift_bad hp']
    · rw [lift_good hp']
      exact (act m g).commutes x.1.2 |>.symm
  · rw [lift_good hp]
    by_cases hp' : m ≤ p'
    · rw [lift_bad hp']
      exact (act m f).commutes x.1.2
    · rw [lift_good hp']
      exact Subtype.ext (Prod.ext (h x.1.1) rfl)

/-- In the augmentation ideal the correct modulus for membership in `pR` is
`pB · mB`, not just `pB`. This also works for nonprincipal ideals. -/
theorem mem_fiberIdeal_of_product {x : order B m} (h₂ : x.1.2 = 0)
    (h₁ : x.1.1 ∈ p.map (algebraMap A B) * m.map (algebraMap A B)) :
    x ∈ p.map (algebraMap A (order B m)) := by
  let J := m.map (algebraMap A B)
  let P := p.map (algebraMap A (order B m))
  have hx : x.1.1 ∈ p • J.restrictScalars A := by
    rw [← Submodule.restrictScalars_map_smul_eq, Ideal.smul_eq_mul]
    exact h₁
  have aux : ∃ y ∈ P, y.1 = (x.1.1, 0) := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      let z : order B m := ⟨(b, 0), mem_order.mpr (by simpa using (show b ∈ J from hb))⟩
      refine ⟨algebraMap A (order B m) a * z, P.mul_mem_right _ (Ideal.mem_map_of_mem _ ha), ?_⟩
      exact Prod.ext (Algebra.smul_def a b).symm (mul_zero a)
    · rintro b c ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
      refine ⟨u + v, P.add_mem hu hv, ?_⟩
      change u.1 + v.1 = _
      rw [eu, ev]
      exact Prod.ext rfl (zero_add _)
  obtain ⟨y, hy, ey⟩ := aux
  have : x = y := Subtype.ext ((Prod.ext rfl h₂ : x.1 = (x.1.1, 0)).trans ey.symm)
  exact this.symm ▸ hy

/-- The augmentation ideal in every bad special fiber is square-zero. -/
theorem square_zero_bad (hp : m ≤ p) {x y : order B m} (hx : x.1.2 = 0) (hy : y.1.2 = 0) :
    x * y ∈ p.map (algebraMap A (order B m)) := by
  have mx := mem_order.mp x.2
  have my := mem_order.mp y.2
  rw [hx, map_zero, sub_zero] at mx
  rw [hy, map_zero, sub_zero] at my
  apply mem_fiberIdeal_of_product (x := x * y)
  · change x.1.2 * y.1.2 = 0
    rw [hx, zero_mul]
  · exact Ideal.mul_mem_mul (Ideal.map_mono hp mx) my

private theorem pow_add_square_zero {T : Type*} [CommRing T] (a b : T) (hb : b * b = 0) (n : ℕ) :
    (a + b) ^ (n + 1) = a ^ (n + 1) + (↑(n + 1 : ℕ) : T) * a ^ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a + b) (n + 1), ih, pow_succ a (n + 1), pow_succ a n]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination ((n : T) + 1) * a ^ n * hb

section Residue

variable [p.IsMaximal] [Finite (A ⧸ p)]

private theorem scalar_frobenius (p : Ideal A) [p.IsMaximal] [Finite (A ⧸ p)] (a : A) :
    a - a ^ Nat.card (A ⧸ p) ∈ p := by
  let := Fintype.ofFinite (A ⧸ p)
  let := Ideal.Quotient.field p
  rw [← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem collapse_frobenius (hp : m ≤ p) (x : order B m) :
    collapse B m x - x ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A (order B m)) := by
  let P := p.map (algebraMap A (order B m))
  let π := Ideal.Quotient.mk P
  let a := collapse B m x
  have ha : a - a ^ Nat.card (A ⧸ p) ∈ P := by
    have h := Ideal.mem_map_of_mem (algebraMap A (order B m)) (scalar_frobenius p x.1.2)
    rw [map_sub, map_pow] at h
    exact h
  have hq : (Nat.card (A ⧸ p) : (order B m) ⧸ P) = 0 := by
    have h : (Nat.card (A ⧸ p) : A) ∈ p := by
      let := Fintype.ofFinite (A ⧸ p)
      let := Ideal.Quotient.field p
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Nat.card_eq_fintype_card,
        FiniteField.cast_card_eq_zero]
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (algebraMap A (order B m)) h)
    rwa [map_natCast, map_natCast] at e
  have hx : (x - a).1.2 = 0 := sub_self _
  have hb : π (x - a) * π (x - a) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (square_zero_bad hp hx hx)
  rw [← Ideal.Quotient.eq]
  refine (Ideal.Quotient.eq.mpr ha).trans ?_
  rw [map_pow, map_pow]
  change π a ^ _ = π x ^ _
  have e : π x = π a + π (x - a) := by rw [map_sub, add_sub_cancel]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := A ⧸ p)).ne'
  rw [hn, Nat.succ_eq_add_one] at hq ⊢
  rw [e]
  exact ((pow_add_square_zero (π a) _ hb n).trans (by rw [hq, zero_mul, zero_mul, add_zero])).symm

theorem act_frobenius (hp : ¬ m ≤ p) {f : B →ₐ[A] B}
    (hf : ∀ b, f b - b ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A B)) (x : order B m) :
    act m f x - x ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A (order B m)) := by
  let y := act m f x - x ^ Nat.card (A ⧸ p)
  have h₂ : y.1.2 ∈ p := by
    change (augmentation m) y ∈ p
    unfold y
    rw [map_sub, map_pow]
    exact scalar_frobenius p x.1.2
  have h₁ : y.1.1 ∈ p.map (algebraMap A B) := by
    change ((AlgHom.fst A B A).comp (order B m).val) y ∈ p.map (algebraMap A B)
    unfold y
    rw [map_sub, map_pow]
    exact hf _
  have hc : IsCoprime (p.map (algebraMap A B)) (m.map (algebraMap A B)) := by
    have he : p ⊔ m = ⊤ := Ideal.IsMaximal.out.2 _
      (lt_of_le_not_ge le_sup_left (fun h ↦ hp (le_sup_right.trans h)))
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup, he, Ideal.map_top]
  have hscalar := Ideal.mem_map_of_mem (algebraMap A (order B m)) h₂
  change y ∈ _
  refine (Submodule.sub_mem_iff_left _ hscalar).mp ?_
  apply mem_fiberIdeal_of_product
  · exact sub_self _
  · rw [Ideal.mul_eq_inf_of_isCoprime hc]
    exact ⟨sub_mem h₁ (Ideal.mem_map_of_mem _ h₂), mem_order.mp y.2⟩

/-- The congruence holds in the actual special fiber, even at ramified primes. -/
theorem lift_frobenius {f : B →ₐ[A] B}
    (hf : ¬ m ≤ p → ∀ b, f b - b ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A B))
    (x : order B m) : lift m p f x - x ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A (order B m)) := by
  by_cases h : m ≤ p
  · rw [lift_bad h]
    exact collapse_frobenius h x
  · rw [lift_good h]
    exact act_frobenius h (hf h) x

end Residue

section Localization

open TensorProduct

variable {K H : Type*} [CommRing K] [CommRing H] [Algebra A K] [Algebra A H]
    [Algebra K H] [IsScalarTower A K H] (S : Submonoid A) [IsLocalization S K]
    (j : B →ₐ[A] H) [IsLocalizedModule S j.toLinearMap]

variable (m K) in
/-- The two projections followed by the maps to the localized algebras. -/
def toProduct : order B m →ₐ[A] H × K :=
  (j.prodMap (Algebra.ofId A K)).comp (order B m).val

theorem smul_mem_order {d : A} (hd : d ∈ m) (x : B × A) : d • x ∈ order B m := by
  apply mem_order.mpr
  change d • x.1 - algebraMap A B (d * x.2) ∈ _
  rw [Algebra.smul_def, map_mul, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hd)

include S in
theorem localized (hm : ∃ d : S, (d : A) ∈ m) :
    IsLocalizedModule S (toProduct m K j).toLinearMap where
  map_units s := by
    rw [← (Algebra.lsmul A (A := K) A (H × K)).commutes]
    exact (IsLocalization.map_units K s).map _
  surj y := by
    obtain ⟨d, hd⟩ := hm
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj S j.toLinearMap y.1
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalizedModule.surj S (Algebra.linearMap A K) y.2
    let z := ((t : A) • b, (s : A) • a)
    refine ⟨(⟨(d : A) • z, smul_mem_order hd z⟩, d * (t * s)), Prod.ext ?_ ?_⟩
    · change ((d : A) * ((t : A) * (s : A))) • y.1 = j ((d : A) • ((t : A) • b))
      change (s : A) • y.1 = j b at hs
      rw [mul_smul, mul_smul, hs, map_smul, map_smul]
    · change ((d : A) * ((t : A) * (s : A))) • y.2 =
        Algebra.linearMap A K ((d : A) • ((s : A) • a))
      change (t : A) • y.2 = Algebra.linearMap A K a at ht
      rw [mul_comm (t : A), mul_smul, mul_smul, ht, map_smul, map_smul]
  exists_of_eq {x y} h := by
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := j.toLinearMap)
      (x₁ := x.1.1) (x₂ := y.1.1) (congrArg Prod.fst h)
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := Algebra.linearMap A K)
      (x₁ := x.1.2) (x₂ := y.1.2) (congrArg Prod.snd h)
    refine ⟨t * s, Subtype.ext <| Prod.ext ?_ ?_⟩
    · change (t * s) • x.1.1 = (t * s) • y.1.1
      rw [mul_smul, mul_smul, hs]
    · change (t * s) • x.1.2 = (t * s) • y.1.2
      rw [mul_comm, mul_smul, mul_smul, ht]

variable (K) in
/-- Inverting any multiplicative set meeting the modulus undoes the gluing. -/
noncomputable def split (hm : ∃ d : S, (d : A) ∈ m) :
    K ⊗[A] (order B m) ≃ₐ[K] H × K := by
  let f := toProduct m K j
  let := f.toRingHom.toAlgebra
  have : IsScalarTower A (order B m) (H × K) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have : Algebra.IsPushout A K (order B m) (H × K) :=
    ⟨(isLocalizedModule_iff_isBaseChange S K _).mp (localized S j hm)⟩
  exact Algebra.IsPushout.equiv A K (order B m) (H × K)

end Localization

end TorsionFields.Rigidity.ProperRealization
