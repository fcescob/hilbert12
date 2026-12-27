import Universal.PhaseOrbit
import Universal.Cone
import Universal.Automorphisms
import NormalFourier

/-! Sections 5 and 6. The finite image records the target action, the action on
the argument, and all character labels through the order of the argument. -/

noncomputable section
namespace TorsionFields
open Finset IntermediateField
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]

def tracePoint (L : IntermediateField K ℂ) (z : ℂ) : L :=
  Algebra.trace L L⟮z⟯ (IntermediateField.AdjoinSimple.gen L z) /
    (Module.finrank L L⟮z⟯ : L)

def projected (L : IntermediateField K ℂ) (z : ℂ) (g : Gal(L/K)) : ℂ :=
  (g (tracePoint L z) : ℂ)

def CompletelyNormal (L : IntermediateField K ℂ) (y : L) : Prop :=
  ∀ E : IntermediateField K L, ∃ b : Module.Basis (Gal(L/E)) E L, ∀ h, b h = h y

def TraceConclusion (L : IntermediateField K ℂ) (z : ℂ) : Prop :=
  L ≤ IntermediateField.adjoin K {z} ∧ CompletelyNormal L (tracePoint L z) ∧
  ∀ g : Gal(L/K), IntermediateField.adjoin K {projected L z g} = L

def Compatible (x : K) (L : IntermediateField K ℂ) : Prop :=
  ∀ (v w : K →+* ℝ), |v x| ≤ 1 → |w x| ≤ 1 → ∀ σ τ : Gal(ℂ/K),
    realAction K v σ → realAction K w τ → ∀ z ∈ L, σ z = τ z

def Covered (x : K) (L : IntermediateField K ℂ) [Normal K L] (k : ℕ) : Prop :=
  ∀ χ : Gal(L/K) →* ℂ, Occurs x k (fun σ => χ (σ.restrictNormal L))

def coeff {R : Type} [Group R] [Fintype R] (f : R → ℂ) (χ : R →* ℂ) : ℂ :=
  (∑ g, f g * χ g⁻¹) / (Fintype.card R : ℂ)

def Positive {R : Type} [Group R] [Fintype R] (f : R → ℂ) : Prop :=
  ∀ χ : R →* ℂ, 0 < l (coeff f χ)

abbrev Levels (n : ℕ) := ↥(Finset.Icc 2 n)

structure Model (x : K) (L : IntermediateField K ℂ) [Normal K L]
    (n : ℕ) [NeZero n] (R : Type) [CommGroup R] where
  read : Gal(ℂ/K) →* R
  onto : Function.Surjective read
  res : R →* Gal(L/K)
  res_read : ∀ g, res (read g) = g.restrictNormal L
  power : R →* (ZMod n)ˣ
  power_read : ∀ g, power (read g) = cyc n g.toRingEquiv
  modeAt : ∀ k : Levels n, Word k.val → R →* ℂ
  mode_read : ∀ k u g, modeAt k u (read g) = mode (algebraMap K ℂ x) u g.toRingEquiv

variable {x : K} {L : IntermediateField K ℂ} [Normal K L] {n : ℕ} [NeZero n]
  {R : Type} [CommGroup R]

def Model.eval (M : Model x L n R) (u : (ZMod n)ˣ) (g : R) : ℂ :=
  let q := principal n ^ (M.power g * u).val.val
  2 + q + ∑ k : Levels n, (d k.val : ℂ) * W q k.val *
    (∑ a : Word k.val, weight (algebraMap K ℂ x) a * M.modeAt k a g)

def Model.avg (M : Model x L n R) (g : R) : ℂ :=
  (∑ u, M.eval u g) / (Fintype.card (ZMod n)ˣ : ℂ)

def margin (J : ℕ) : ℝ := d J / (2 * ((J : ℝ) * Fintype.card (Block J)) ^ J)

end TorsionFields
