import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.General.Geometry.SerreTheorem

/-! Removing denominators from rational CM scalars, and prime-to-characteristic units. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField New New.Variety
open scoped MonoidalCategory

namespace TorsionFields.Geometry.CMModel

variable {k E : Type} [Field k] [Field E] [NumberField E]
  {A : Over (Spec (.of k))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]

/-- Detect divisibility on a kernel, then cancel the corresponding factor by
precomposition with the finite flat surjection `[d]`. -/
private theorem cancel_scalar_factor (g : A ⟶ A) [IsAdditive g] {d : ℕ} (hd : d ≠ 0)
    (detect : ∀ a : 𝓞 E, (∀ {T : Over (Spec (.of k))} (x : T ⟶ A),
      d • x = 0 → a • x = 0) → (d : 𝓞 E) ∣ a)
    {n : ℕ} {a : 𝓞 E} (eqn : (d * n) • g = a • 𝟙 A) :
    ∃ b : 𝓞 E, n • g = b • 𝟙 A := by
  have ha : (d : 𝓞 E) ∣ a := by
    apply detect
    intro T x hx
    rw [← Category.comp_id x, ← ModuleObj.comp_smul, ← eqn, comp_nsmul, Nat.mul_comm,
      mul_smul, ← nsmul_comp, hx, AddMonObj.zero_comp, smul_zero]
  obtain ⟨b, rfl⟩ := ha
  have isog := isIsogeny_globalOrderScalar A (d : 𝓞 E) (Nat.cast_ne_zero.mpr hd)
  rw [Nat.cast_smul_eq_nsmul] at isog
  have : Epi (d • 𝟙 A).left := Flat.epi_of_flat_of_surjective _
  have : Epi (d • 𝟙 A) := Over.epi_of_epi_left _
  refine ⟨b, (cancel_epi (d • 𝟙 A)).mp ?_⟩
  rw [comp_nsmul, nsmul_comp, Category.id_comp, ModuleObj.comp_smul, Category.comp_id]
  rw [Nat.mul_comm, mul_smul, mul_comm (d : 𝓞 E), mul_smul, Nat.cast_smul_eq_nsmul] at eqn
  exact eqn

/-- A rational order scalar which is an additive endomorphism is integral.
Only the characteristic factor needs a scheme-theoretic kernel test. For the
entire prime-to-`p` part a single point with the indicated annihilator suffices. -/
theorem exists_integral_scalar {p : ℕ} [hp : Fact p.Prime]
    (primeTo : ∀ n : ℕ, n ≠ 0 → n.Coprime p →
      ∃ x : 𝟙_ _ ⟶ A, n • x = 0 ∧ ∀ a : 𝓞 E, a • x = 0 ↔ (n : 𝓞 E) ∣ a)
    (atP : ∀ a : 𝓞 E, (∀ {T : Over (Spec (.of k))} (x : T ⟶ A),
      p • x = 0 → a • x = 0) → (p : 𝓞 E) ∣ a)
    (g : A ⟶ A) [IsAdditive g] {m : ℤ} (hm : m ≠ 0) {a : 𝓞 E}
    (eqn : m • g = a • 𝟙 A) : ∃ b : 𝓞 E, g = b • 𝟙 A := by
  have pos : ∃ c : 𝓞 E, m.natAbs • g = c • 𝟙 A := by
    rcases m.natAbs_eq with h | h
    · rw [h, natCast_zsmul] at eqn
      exact ⟨a, eqn⟩
    · rw [h, neg_zsmul, natCast_zsmul] at eqn
      exact ⟨-a, by rw [neg_smul, ← eqn, neg_neg]⟩
  suffices ∀ n : ℕ, n ≠ 0 → (∃ c : 𝓞 E, n • g = c • 𝟙 A) → ∃ b : 𝓞 E, g = b • 𝟙 A from
    this m.natAbs (Int.natAbs_ne_zero.mpr hm) pos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro hn ⟨c, hc⟩
    by_cases h : p ∣ n
    · obtain ⟨r, rfl⟩ := h
      have hr := (Nat.mul_ne_zero_iff.mp hn).2
      exact ih r (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr) hp.out.one_lt) hr
        (cancel_scalar_factor g hp.out.ne_zero atP hc)
    · obtain ⟨x, hx, ann⟩ := primeTo n hn (hp.out.coprime_iff_not_dvd.mpr h).symm
      rw [← Nat.mul_one n] at hc
      obtain ⟨b, hb⟩ := cancel_scalar_factor g hn (fun a h ↦ (ann a).mp (h x hx)) hc
      exact ⟨b, by rwa [one_smul] at hb⟩

/-- Injectivity on `n`-torsion detects a unit of the order modulo `n`, using
only one point whose annihilator is exactly `(n)`. -/
theorem isUnit_mod_of_injective_on_torsion {n : ℕ} (hn : n ≠ 0)
    (point : ∃ x : 𝟙_ _ ⟶ A, n • x = 0 ∧ ∀ a : 𝓞 E, a • x = 0 ↔ (n : 𝓞 E) ∣ a)
    {b : 𝓞 E} (inj : ∀ x : 𝟙_ _ ⟶ A, n • x = 0 → b • x = 0 → x = 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 E)}) b) := by
  obtain ⟨x, hx, ann⟩ := point
  let I := Ideal.span {(n : 𝓞 E)}
  let q := Ideal.Quotient.mk I
  have : Finite (𝓞 E ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn))
  have reg : Function.Injective (fun y ↦ q b * y) := by
    intro u v huv
    apply sub_eq_zero.mp
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u - v)
    have hba : (n : 𝓞 E) ∣ b * a := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, ha, mul_sub, sub_eq_zero]
      exact huv
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← ann]
    exact inj _ (by rw [smul_comm n a, hx, smul_zero]) (by rw [← mul_smul]; exact (ann _).mpr hba)
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective reg 1
  exact IsUnit.of_mul_eq_one v hv

variable {B : Over (Spec (.of k))} [AddObj B]

omit [IsAbelianScheme A] [AddObj B] in
/-- A relative Frobenius, specified by its composite with the projection back
from the twist, is injective on field-valued points. -/
theorem frobenius_injective_on_points {p : ℕ} [Fact p.Prime] [CharP k p]
    {F : A ⟶ B} {π : B.left ⟶ A.left} {h : ℕ}
    (frob : F.left ≫ π = absFrobenius (l := p) h A) :
    Function.Injective (fun x : 𝟙_ _ ⟶ A ↦ x ≫ F) := by
  intro x y heq
  have he : x.left ≫ absFrobenius (l := p) h A = y.left ≫ absFrobenius (l := p) h A := by
    rw [← frob, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
    exact congrArg (fun t ↦ t.left ≫ π) heq
  rw [comp_absFrobenius, comp_absFrobenius] at he
  exact Over.OverMorphism.ext ((cancel_epi (specMap (frobPow (CharP.cast_eq_zero k p) h))).mp he)

/-- If `[b]` is Frobenius followed by `c`, and `c` has a companion of
composite `[m₀]`, then `b` is invertible modulo every level prime to `p m₀`.
Neither `c` nor its companion is required to be an isomorphism. -/
theorem isUnit_mod_of_frobenius_companion {p : ℕ} [Fact p.Prime] [CharP k p]
    (primeTo : ∀ n : ℕ, n ≠ 0 → n.Coprime p →
      ∃ x : 𝟙_ _ ⟶ A, n • x = 0 ∧ ∀ a : 𝓞 E, a • x = 0 ↔ (n : 𝓞 E) ∣ a)
    {F : A ⟶ B} [IsAdditive F] {π : B.left ⟶ A.left} {h : ℕ}
    (frob : F.left ≫ π = absFrobenius (l := p) h A)
    {c : B ⟶ A} {c' : A ⟶ B} [IsAdditive c'] {m₀ : ℕ} (companion : c ≫ c' = m₀ • 𝟙 B)
    {b : 𝓞 E} (scalar : F ≫ c = b • 𝟙 A) {n : ℕ} (hn : n ≠ 0)
    (hp : n.Coprime p) (hm : n.Coprime m₀) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 E)}) b) := by
  apply isUnit_mod_of_injective_on_torsion hn (primeTo n hn hp)
  intro x hx hb
  have kill : m₀ • x = 0 := by
    apply frobenius_injective_on_points frob
    change (m₀ • x) ≫ F = 0 ≫ F
    rw [nsmul_comp, AddMonObj.zero_comp, ← Category.comp_id (x ≫ F), ← comp_nsmul,
      ← companion, ← Category.assoc, Category.assoc x F, scalar, ModuleObj.comp_smul,
      Category.comp_id, hb, AddMonObj.zero_comp]
  have order := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
  rwa [hm.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at order

end TorsionFields.Geometry.CMModel
