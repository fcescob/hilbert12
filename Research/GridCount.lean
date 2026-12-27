import Research.GridCountSeries
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Torsion grids in the formal multiplicative group. Write `N = p^n` and
choose the initial exponent `b` once, after content removal in the coefficient
DVR. At least `∏ i, (N - b i)` points of `μ_N^σ` are nonzeros, and the zero
proportion is at most `(∑ i, b i) / N`. The splitting DVR may vary with `n`. -/

noncomputable section
namespace TorsionFields.Rigidity.GridCount
open scoped Classical
open IsLocalRing MvPowerSeries

variable {σ R S : Type*} [CommRing S] [IsDomain S] {N p n : ℕ}

/-- The actual roots, not just the elements of exact order `N`. -/
abbrev Root (S : Type*) [CommRing S] (N : ℕ) := {u : S // u ^ N = 1}

/-- Enumerate each root exactly once using a primitive root. -/
def rootEquiv [NeZero N] {ζ : S} (hζ : IsPrimitiveRoot ζ N) : Fin N ≃ Root S N :=
  Equiv.ofBijective (fun j => ⟨ζ ^ j.val, by rw [← pow_mul, Nat.mul_comm, pow_mul,
    hζ.pow_eq_one, one_pow]⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt (congrArg Subtype.val h))
    · intro ξ
      obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one ξ.property
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩)

/-- Formal coordinates of the torsion grid, indexed by exponents. -/
def nodes (σ : Type*) (N : ℕ) (ζ : S) : σ → Fin N → S := fun _ j => ζ ^ j.val - 1

omit [IsDomain S] in
theorem nodes_injective {ζ : S} (hζ : IsPrimitiveRoot ζ N) (i : σ) :
    Function.Injective (nodes σ N ζ i) := by
  intro a b h
  exact Fin.ext (hζ.pow_inj a.isLt b.isLt (sub_left_inj.mp h))

variable [Fact p.Prime]

omit [IsDomain S] in
theorem root_residue [IsLocalRing S] [CharP (ResidueField S) p] {u : S}
    (hu : u ^ (p ^ n) = 1) : residue S (u - 1) = 0 := by
  apply eq_zero_of_pow_eq_zero (n := p ^ n)
  rw [map_sub, sub_pow_char_pow, ← map_pow, hu, map_one, one_pow, sub_self]

variable [CommRing R] [UniformSpace R] [UniformSpace S]

/-- Evaluation in the formal coordinates `Tᵢ = uᵢ - 1`. -/
def torsionValue (φ : R →+* S) (f : MvPowerSeries σ R) (u : σ → Root S N) : S :=
  eval₂ φ (fun i => (u i).val - 1) f

variable [Fintype σ] {φ : R →+* S} {f : MvPowerSeries σ R}

theorem torsion_card_eq [NeZero N] {ζ : S} (hζ : IsPrimitiveRoot ζ N) (P : S → Prop) :
    Nat.card {u : σ → Root S N // P (torsionValue φ f u)} =
      Fintype.card {j // P (eval₂ φ (point (nodes σ N ζ) j) f)} := by
  let e : (σ → Fin N) ≃ (σ → Root S N) := Equiv.piCongrRight (fun _ => rootEquiv hζ)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).symm

variable [IsDomain R] [IsDiscreteValuationRing R] [IsUniformAddGroup R] [IsTopologicalRing R]
    {m : MonomialOrder σ} {b : σ →₀ ℕ}

section Level
variable [IsDiscreteValuationRing S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [CharP (ResidueField S) p]
    [IsLocalHom φ] {ζ : S}

/-- Indexed form of the product estimate, for use with explicit torsion
parametrizations. `ζ` need not belong to the coefficient DVR. -/
theorem torsion_product (hf : InitialAfterContent m f b) (hS : IsAdic (maximalIdeal S))
    (hφ : Continuous φ) (hφi : Function.Injective φ) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ∏ i, (p ^ n - b i) ≤ Fintype.card
      {j // eval₂ φ (point (nodes σ (p ^ n) ζ) j) f ≠ 0} := by
  apply card_nonzero_eval₂ hS hφ hφi (nodes_injective hζ) _ hf
  intro _ j
  apply root_residue (p := p) (n := n)
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- Lower bound for nonzeros on `μ_(p^n)^σ`. -/
theorem torsion_nonzero (hf : InitialAfterContent m f b) (hS : IsAdic (maximalIdeal S))
    (hφ : Continuous φ) (hφi : Function.Injective φ) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ∏ i, (p ^ n - b i) ≤ Nat.card
      {u : σ → Root S (p ^ n) // torsionValue φ f u ≠ 0} := by
  rw [torsion_card_eq hζ (fun y => y ≠ 0)]
  simpa only [← Nat.card_eq_fintype_card] using torsion_product hf hS hφ hφi hζ

/-- Proportion bound with denominators cleared. -/
theorem torsion_zero_mul (hf : InitialAfterContent m f b) (hS : IsAdic (maximalIdeal S))
    (hφ : Continuous φ) (hφi : Function.Injective φ) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Nat.card {u : σ → Root S (p ^ n) // torsionValue φ f u = 0} * p ^ n ≤
      (∑ i, b i) * (p ^ n) ^ Fintype.card σ := by
  rw [torsion_card_eq hζ (fun y => y = 0)]
  exact zero_mul_le_of_product (torsion_product hf hS hφ hφi hζ)

/-- Explicit codimension-one upper bound for zeros on `μ_(p^n)^σ`. -/
theorem torsion_zero (hf : InitialAfterContent m f b) (hS : IsAdic (maximalIdeal S))
    (hφ : Continuous φ) (hφi : Function.Injective φ) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Nat.card {u : σ → Root S (p ^ n) // torsionValue φ f u = 0} ≤
      (∑ i, b i) * (p ^ n) ^ (Fintype.card σ - 1) := by
  rw [torsion_card_eq hζ (fun y => y = 0)]
  exact zero_le_of_product (pow_pos (Fact.out : p.Prime).pos _)
    (torsion_product hf hS hφ hφi hζ)

end Level

/-- For a fixed nonzero series the zero densities are summable, even with a
different complete splitting DVR and coefficient embedding at every level. -/
theorem summable_torsion_zeros [LinearOrder σ] (hf : f ≠ 0)
    {T : ℕ → Type*} [∀ n, CommRing (T n)] [∀ n, IsDomain (T n)]
    [∀ n, IsDiscreteValuationRing (T n)] [∀ n, UniformSpace (T n)]
    [∀ n, IsUniformAddGroup (T n)] [∀ n, IsTopologicalRing (T n)]
    [∀ n, IsLinearTopology (T n) (T n)] [∀ n, CompleteSpace (T n)] [∀ n, T2Space (T n)]
    [∀ n, CharP (ResidueField (T n)) p] (hT : ∀ n, IsAdic (maximalIdeal (T n)))
    (ψ : ∀ n, R →+* T n) [∀ n, IsLocalHom (ψ n)] (hψ : ∀ n, Continuous (ψ n))
    (hψi : ∀ n, Function.Injective (ψ n)) {ζ : ∀ n, T n}
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) :
    Summable (fun n => (Nat.card {u : σ → Root (T n) (p ^ n) //
      torsionValue (ψ n) f u = 0} : ℝ) / ((p : ℝ) ^ n) ^ Fintype.card σ) := by
  obtain ⟨b, hb⟩ := exists_initial MonomialOrder.lex hf
  apply summable_densities (C := ∑ i, b i) (Fact.out : p.Prime).one_lt
  exact fun n => torsion_zero_mul hb (hT n) (hψ n) (hψi n) (hζ n)

end TorsionFields.Rigidity.GridCount
