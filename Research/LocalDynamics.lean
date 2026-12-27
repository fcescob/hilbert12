import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Integral preperiodic points of a Frobenius lift. On a completed affine chart,
`φ` is finite (it is finite modulo `p`). We use divisibility, normalizing the
valuation of the target uniformizer to one, so the valuation of `p` is `e`.
The separation constant is chosen before the target domain or point. -/
namespace TorsionFields.RayWave.LocalDynamics
open scoped Classical
open Function Polynomial

/-- The last distinct pair has contact at most `e * B`. Peel off at most
`B - 1` additive steps; the remaining steps have growth factor at least `q`. -/
theorem depth_bound {q e B m : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) (hB : 1 ≤ B)
    (d : ℕ → ℕ) (h0 : 1 ≤ d 0)
    (step : ∀ i, min (q * d i) (e + d i) ≤ d (i + 1)) (last : d m ≤ e * B) :
    q ^ (m + 1) ≤ e * q ^ B := by
  have small : ∀ i, d i ≤ e → q ^ i ≤ d i := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hm : q * d i ≤ d (i + 1) := by
        rcases min_le_iff.mp (step i) with h | h
        · exact h
        · have hz : d i = 0 := by omega
          simp [hz]
      have hle : d i ≤ q * d i := Nat.le_mul_of_pos_left _ (by omega)
      rw [pow_succ']
      exact (Nat.mul_le_mul_left q (ih (by omega))).trans hm
  have peel : ∀ j k, d (k + j) ≤ e * (j + 1) → d k ≤ e := by
    intro j
    induction j with
    | zero => intro k hk; simpa using hk
    | succ j ih =>
      intro k hk
      apply ih k
      have hmul := Nat.mul_le_mul_right (d (k + j)) hq
      have hle : e ≤ e * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rw [← Nat.add_assoc, Nat.mul_succ] at hk
      rcases min_le_iff.mp (step (k + j)) with h | h <;> omega
  cases B with
  | zero => omega
  | succ b =>
    by_cases h : m ≤ b
    · exact (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h)).trans
        (Nat.le_mul_of_pos_left _ he)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [Nat.add_comm b k] at last ⊢
    have hk := peel b k last
    rw [Nat.add_assoc, pow_add]
    exact Nat.mul_le_mul_right _ ((small k hk).trans hk)

variable {A : Type*} [CommRing A] {R : Type} [CommRing R]
variable {p q f e m : ℕ} {φ : A →+* A} {π : R} {x y : A →+* R}

/-- Pullback on functions induces forward iteration on integral points. -/
def advance (φ : A →+* A) (x : A →+* R) : A →+* R := x.comp φ

/-- Contact at least `m` in uniformizer units, including coincident points. -/
def Contact (π : R) (m : ℕ) (x y : A →+* R) : Prop := ∀ a, π ^ m ∣ x a - y a

/-- Congruence on the whole coordinate ring, not only on residue-field points. -/
def Lifts (φ : A →+* A) (p q : ℕ) : Prop := ∀ a, ∃ b, φ a = a ^ q + p * b

private lemma correction (hp : p.Prime) (hφ : Lifts φ p (p ^ f))
    (h : Contact π m x y) (a : A) :
    ∃ z, π ^ m ∣ z ∧ x (φ a) - y (φ a) = (x a - y a) ^ (p ^ f) + p * z := by
  obtain ⟨b, hb⟩ := hφ a
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp (x a - y a) (y a) f
  rw [sub_add_cancel] at hc
  refine ⟨(x a - y a) * y a * c + (x b - y b),
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h a) _) _) (h b), ?_⟩
  simp only [hb, map_add, map_pow, map_mul, map_natCast, hc]
  ring

/-- One step of the valuation recurrence, in its congruence form. -/
theorem contact_step (hp : p.Prime) (hφ : Lifts φ p (p ^ f))
    (he : π ^ e ∣ (p : R)) (h : Contact π m x y) :
    Contact π (min (p ^ f * m) (e + m)) (advance φ x) (advance φ y) := by
  intro a
  obtain ⟨z, hz, ha⟩ := correction hp hφ h a
  change _ ∣ x (φ a) - y (φ a)
  rw [ha]
  apply dvd_add
  · apply dvd_trans (pow_dvd_pow π (min_le_left _ _))
    rw [Nat.mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (h a) _
  · apply dvd_trans (pow_dvd_pow π (min_le_right _ _))
    rw [pow_add]
    exact mul_dvd_mul he hz

private lemma contact_of_meeting (hp : p.Prime) (hφ : Lifts φ p (p ^ f))
    (hπ : Prime π) (he : π ∣ (p : R))
    (h : (advance φ)^[m] x = (advance φ)^[m] y) : Contact π 1 x y := by
  induction m generalizing x y with
  | zero =>
    change x = y at h
    subst y
    intro a
    simp
  | succ m ih =>
    have hnext := ih (x := advance φ x) (y := advance φ y) h
    intro a
    obtain ⟨z, _, ha⟩ := correction hp hφ (π := π) (m := 0) (x := x) (y := y)
      (by intro b; simp) a
    have hd : π ^ 1 ∣ x (φ a) - y (φ a) := hnext a
    rw [pow_one, ha] at hd
    rw [pow_one]
    apply hπ.dvd_of_dvd_pow (n := p ^ f)
    simpa using dvd_sub hd (dvd_mul_of_dvd_left he z)

private lemma iterate_apply (φ : A →+* A) (y : A →+* R) (i : ℕ) (a : A) :
    ((advance φ)^[i] y) a = y (φ^[i] a) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply' (advance φ)]
    exact ih (φ a)

section Periodic
variable [IsDomain R]

private lemma cancel_step {a b : R} (hp : (p : R) ≠ 0) (hq : 2 ≤ q)
    (ha : (p : R) ^ m ∣ a) (h : (p : R) ^ (m + 1) ∣ a ^ q + p * b) :
    (p : R) ^ m ∣ b := by
  by_cases hm : m = 0
  · simp [hm]
  have hmq : m + 1 ≤ m * q := by have := Nat.mul_le_mul_left m hq; omega
  have hd := pow_dvd_pow_of_dvd ha q
  rw [← pow_mul] at hd
  have hs := dvd_sub h ((pow_dvd_pow _ hmq).trans hd)
  rw [add_sub_cancel_left, pow_succ'] at hs
  exact (mul_dvd_mul_iff_left hp).mp hs

/-- Periodicity forces `p`-adic divisibility to propagate around the cycle.
This does not require the target modulo `p` to be reduced. -/
private lemma periodic_dvd {r : ℕ} (hp : (p : R) ≠ 0) (hq : 2 ≤ q)
    (hφ : Lifts φ p q) (hy : (advance φ)^[r + 1] y = y) (m : ℕ) :
    ∀ a, (p : R) ^ m ∣ y a → (p : R) ^ m ∣ y (φ a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro a ha
    let z := (advance φ)^[r] y
    have hz (b : A) : z (φ b) = y b := by
      rw [iterate_succ_apply'] at hy
      exact DFunLike.congr_fun hy b
    have ha' := (pow_dvd_pow (p : R) (Nat.le_succ m)).trans ha
    have propagate (i : ℕ) : (p : R) ^ m ∣ y (φ^[i] a) := by
      induction i with
      | zero => exact ha'
      | succ i hi => rw [iterate_succ_apply']; exact ih _ hi
    have hz' : (p : R) ^ m ∣ z a := by
      unfold z
      rw [iterate_apply]
      exact propagate r
    obtain ⟨b, hb⟩ := hφ a
    have hzb : (p : R) ^ m ∣ z b := by
      apply cancel_step hp hq hz'
      have h := hz a
      rw [hb, map_add, map_pow, map_mul, map_natCast] at h
      rw [h]
      exact ha
    have hyb : (p : R) ^ m ∣ y b := by
      rw [← hz b]
      unfold z
      rw [iterate_apply, ← iterate_succ_apply, iterate_succ_apply']
      apply ih
      rwa [← iterate_apply]
    rw [hb, map_add, map_pow, map_mul, map_natCast]
    apply dvd_add (dvd_trans ha (dvd_pow_self _ (by omega)))
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl hyb

end Periodic

/-- `p`-adically separated integral targets of characteristic not dividing `p`. -/
structure SeparatedAt (p : ℕ) (R : Type) [CommRing R] : Prop where
  nonzero : (p : R) ≠ 0
  separated : ∀ z : R, (∀ i : ℕ, (p : R) ^ i ∣ z) → z = 0

variable [IsNoetherianRing A]

/-- For each function, a single congruence tests vanishing on periodic points.
The bound is the stabilization index of the ideals of successive corrections,
plus one. No choice of a smooth coordinate system is used. -/
theorem periodic_vanishing (hq : 2 ≤ q) (hφ : Lifts φ p q) (a : A) :
    ∃ B : ℕ, ∀ {S : Type} [CommRing S] [IsDomain S], SeparatedAt p S →
      ∀ (y : A →+* S) (r : ℕ), (advance φ)^[r + 1] y = y →
      (p : S) ^ B ∣ y a → y a = 0 := by
  choose δ hδ using (show Lifts φ p q from hφ)
  let u (i : ℕ) := δ^[i] a
  have hu (i : ℕ) : φ (u i) = u i ^ q + p * u (i + 1) := by
    simp only [u, iterate_succ_apply' δ, hδ]
  let I : ℕ →o Ideal A :=
    { toFun := fun n => Ideal.span (u '' Set.Iic n)
      monotone' := fun _ _ h => Ideal.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h)) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) I
  refine ⟨N + 1, ?_⟩
  intro S _ _ hp y r hy ha
  have init : ∀ i k : ℕ, i + k = N + 1 → (p : S) ^ k ∣ y (u i) := by
    intro i
    induction i with
    | zero => intro k hk; rw [show k = N + 1 by omega]; exact ha
    | succ i ih =>
      intro k hk
      have h := ih (k + 1) (by omega)
      have h' := periodic_dvd hp.nonzero hq hφ hy (k + 1) _ h
      rw [hu, map_add, map_pow, map_mul, map_natCast] at h'
      exact cancel_step hp.nonzero hq ((pow_dvd_pow _ (Nat.le_succ k)).trans h) h'
  have hI : I N ≤ Ideal.comap y (Ideal.span {(p : S)}) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change i ≤ N at hi
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (by omega : N + 1 - i ≠ 0)).trans (init i _ (by omega))
  have first (i : ℕ) : (p : S) ∣ y (u i) := by
    have hi : u i ∈ I N := by
      rw [hN (max i N) (le_max_right _ _)]
      exact Ideal.subset_span ⟨i, le_max_left i N, rfl⟩
    exact Ideal.mem_span_singleton.mp (hI hi)
  have all (k : ℕ) : ∀ i, (p : S) ^ k ∣ y (u i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      have hpow : (p : S) ^ (k + 1) ∣ y (u i) ^ q := by
        apply dvd_trans _ (pow_dvd_pow _ hq)
        rw [pow_succ, sq]
        exact mul_dvd_mul (ih i) (first i)
      have forward : (p : S) ^ (k + 1) ∣ y (φ (u i)) := by
        rw [hu, map_add, map_pow, map_mul, map_natCast]
        apply dvd_add hpow
        rw [pow_succ']
        exact mul_dvd_mul dvd_rfl (ih _)
      have loop (j : ℕ) : (p : S) ^ (k + 1) ∣ y (φ^[j] (φ (u i))) := by
        induction j with
        | zero => exact forward
        | succ j hj => rw [iterate_succ_apply']; exact periodic_dvd hp.nonzero hq hφ hy _ _ hj
      have back := loop r
      rw [← iterate_succ_apply, ← iterate_apply, hy] at back
      exact back
  exact hp.separated _ fun k => all k 0

private lemma root_separation (hq : 2 ≤ q) (hφ : Lifts φ p q) (P : A[X]) (hP : P.Monic) :
    ∃ B : ℕ, ∀ {S : Type} [CommRing S] [IsDomain S], SeparatedAt p S →
      ∀ (y : A →+* S) (r : ℕ), (advance φ)^[r + 1] y = y →
      ∀ t : S, (p : S) ^ B ∣ t → P.eval₂ y t = 0 → t = 0 := by
  generalize hd : P.natDegree = d
  induction d generalizing P with
  | zero =>
    refine ⟨0, ?_⟩
    intro S _ _ _ y r _ t _ ht
    have hc : P.coeff 0 = 1 := hd ▸ (show P.coeff P.natDegree = 1 from hP)
    rw [eq_C_of_natDegree_eq_zero hd, hc, eval₂_C, map_one] at ht
    exact (one_ne_zero ht).elim
  | succ d ih =>
    have hd' : P.divX.natDegree = d := by rw [natDegree_divX_eq_natDegree_tsub_one, hd]; rfl
    have hm : P.divX.Monic := by
      change P.divX.coeff P.divX.natDegree = 1
      rw [hd', coeff_divX, ← hd]
      exact hP
    obtain ⟨b, hb⟩ := periodic_vanishing hq hφ (P.coeff 0)
    obtain ⟨c, hc⟩ := ih P.divX hm hd'
    refine ⟨max b c, ?_⟩
    intro S _ _ hp y r hy t ht hroot
    have hsum : P.divX.eval₂ y t * t + y (P.coeff 0) = 0 := by
      rw [← eval₂_mul_X, ← eval₂_C, ← eval₂_add, divX_mul_X_add, hroot]
    have hconst : y (P.coeff 0) = 0 := by
      apply hb hp y r hy
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow _ (le_max_left _ _)).trans ht) _)
    rw [hconst, add_zero] at hsum
    rcases mul_eq_zero.mp hsum with h | h
    · exact hc hp y r hy t ((pow_dvd_pow _ (le_max_right _ _)).trans ht) h
    · exact h

omit [IsNoetherianRing A] in
private lemma separating_family {D : Type*} [CommRing D] {g : D →+* A} (hg : g.Finite) :
    ∃ s : Finset A, ∀ {S : Type} [CommRing S] (x y : A →+* S),
      x.comp g = y.comp g → (∀ a ∈ s, x a = y a) → x = y := by
  let _ := g.toAlgebra
  obtain ⟨s, hs⟩ := (show Module.Finite D A from hg).fg_top
  refine ⟨s, ?_⟩
  intro S _ x y hxy h
  ext a
  have ha : a ∈ Submodule.span D (s : Set A) := by rw [hs]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul d a _ ha =>
    rw [Algebra.smul_def, map_mul, map_mul, ha]
    exact congrArg (· * y a) (DFunLike.congr_fun hxy d)

/-- Uniform separation of a periodic point from all other points in its
one-step fiber. No bound on its period or the residue degree is imposed. -/
theorem first_preimage_separation (hq : 2 ≤ q) (hφ : Lifts φ p q) (hfin : φ.Finite) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {S : Type} [CommRing S] [IsDomain S], SeparatedAt p S →
      ∀ (x y : A →+* S) (r : ℕ), (advance φ)^[r + 1] y = y →
      advance φ x = advance φ y → (∀ a, (p : S) ^ B ∣ x a - y a) → x = y := by
  obtain ⟨s, hs⟩ := separating_family hfin
  choose P hP hroot using hfin.to_isIntegral
  choose b hb using fun a => root_separation hq hφ _ ((hP a).map φ |>.comp_X_sub_C (-a))
  refine ⟨s.sup b + 1, Nat.succ_pos _, ?_⟩
  intro S _ _ hp x y r hy hxy h
  apply hs x y hxy
  intro a ha
  apply sub_eq_zero.mp
  apply hb a hp y r hy
  · exact (pow_dvd_pow _ ((Finset.le_sup ha).trans (Nat.le_succ _))).trans (h a)
  · change x.comp φ = y.comp φ at hxy
    rw [eval₂_comp, eval₂_sub, eval₂_X, eval₂_C, map_neg, sub_neg_eq_add, sub_add_cancel,
      eval₂_map, ← hxy, ← hom_eval₂, hroot, map_zero]

/-- A tail of length `m + 1` forces `q ^ (m + 1) ≤ e * q ^ B`, with `q = p ^ f`.
The period used to detect the end of the tail need not be minimal. -/
theorem uniform_ramification (hp : p.Prime) (hq : 2 ≤ p ^ f)
    (hφ : Lifts φ p (p ^ f)) (hfin : φ.Finite) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {S : Type} [CommRing S] [IsDomain S], SeparatedAt p S →
      ∀ (π : S) (e m r : ℕ) (x : A →+* S), Prime π → 1 ≤ e →
      π ^ e ∣ (p : S) → (p : S) ∣ π ^ e →
      (advance φ)^[r + 1] ((advance φ)^[m + 1] x) = (advance φ)^[m + 1] x →
      (advance φ)^[r + 1] ((advance φ)^[m] x) ≠ (advance φ)^[m] x →
      (p ^ f) ^ (m + 1) ≤ e * (p ^ f) ^ B := by
  obtain ⟨B, hB, hsep⟩ := first_preimage_separation hq hφ hfin
  refine ⟨B, hB, ?_⟩
  intro S _ _ hS π e m r x hπ he he₁ he₂ hper htail
  let T := advance (R := S) φ
  let y := T^[r + 1] x
  have shift (i : ℕ) : T^[i] y = T^[r + 1] (T^[i] x) := by
    unfold y
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
  have meet : T^[m + 1] x = T^[m + 1] y := by rw [shift]; exact hper.symm
  have hy : T^[r + 1] (T^[m] y) = T^[m] y := by
    rw [shift m, iterate_succ_apply T r (T^[m] x), ← iterate_succ_apply' T m x,
      ← iterate_add_apply T (r + 1) r, Nat.add_comm (r + 1) r, iterate_add_apply]
    exact congrArg (T^[r]) hper
  let step (v : ℕ) := min (p ^ f * v) (e + v)
  let d (i : ℕ) := step^[i] 1
  have hd (i : ℕ) : d (i + 1) = step (d i) := iterate_succ_apply' step i 1
  have close (i : ℕ) : Contact π (d i) (T^[i] x) (T^[i] y) := by
    induction i with
    | zero => exact contact_of_meeting hp hφ hπ ((dvd_pow_self _ (by omega)).trans he₁) meet
    | succ i ih =>
      rw [hd, iterate_succ_apply' T, iterate_succ_apply' T]
      exact contact_step hp hφ he₁ ih
  apply depth_bound hq he hB d le_rfl (fun i => (hd i).ge)
  by_contra! h
  apply htail
  change T^[r + 1] (T^[m] x) = T^[m] x
  rw [← shift]
  symm
  apply hsep hS _ _ r hy
  · rw [iterate_succ_apply' T, iterate_succ_apply' T] at meet
    exact meet
  intro a
  have hpow := pow_dvd_pow_of_dvd he₂ B
  rw [← pow_mul] at hpow
  exact hpow.trans ((pow_dvd_pow _ h.le).trans (close m a))

end TorsionFields.RayWave.LocalDynamics
