import Research.Geometry.UnitTorus

/-! The split torus and its geometric unit subgroup, in Laurent coordinates.
The topology in `identityComponent` is the Zariski topology of the spectrum. -/
noncomputable section
namespace TorsionFields.Geometry.UnitSpectrum
open NumberField PrimeSpectrum TorsionFields.Rigidity.CM
open scoped Classical

abbrev Weights (K : Type) [Field K] [NumberField K] := Emb K → ℤ
abbrev Laurent (K : Type) [Field K] [NumberField K] := AddMonoidAlgebra ℂ (Weights K)

variable {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℂ A]

abbrev mon (n : Weights K) : Laurent K := AddMonoidAlgebra.of ℂ _ (Multiplicative.ofAdd n)

def eval (x : Emb K → Aˣ) : Laurent K →ₐ[ℂ] A :=
  AddMonoidAlgebra.lift ℂ A (Weights K) {
    toFun n := (character x n.toAdd).val
    map_one' := by simp [character]
    map_mul' := fun a b => congrArg Units.val (character_add x a.toAdd b.toAdd) }

lemma eval_mon (x : Emb K → Aˣ) (n : Weights K) : eval x (mon n) = (character x n).val :=
  AddMonoidAlgebra.lift_of _ _

def coords (u : (𝓞 K)ˣ) (i : Emb K) : ℂˣ :=
  Units.map i.toMonoidHom (RayClass.integralUnitToFieldUnit u)

lemma eval_unit (u : (𝓞 K)ˣ) (n : Weights K) :
    eval (coords u) (mon n) = ∏ i : Emb K, i (u : K) ^ n i := by
  rw [eval_mon,character,Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => Units.val_zpow_eq_zpow_val _ _

def point (u : (𝓞 K)ˣ) : PrimeSpectrum (Laurent K) :=
  ⟨RingHom.ker (eval (coords u)),RingHom.ker_isPrime _⟩

variable (K)

def envelope : Set (PrimeSpectrum (Laurent K)) :=
  closure (Set.range (point (K := K)))

def identityComponent : Set (PrimeSpectrum (Laurent K)) :=
  connectedComponentIn (envelope K) (point 1)

def equations : Ideal (Laurent K) :=
  Ideal.span {f | ∃ n ∈ rowLattice (allRows K), f = mon n - 1}

#print axioms eval_unit
end TorsionFields.Geometry.UnitSpectrum
