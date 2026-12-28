import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Hilbert12.CM

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {m : Modulus K}

/-- The extra flag in a framed point distinguishes the origin, at which there is
no affine Weber coordinate, from points where the Weber function vanishes. -/
def chartValue (hK : ImaginaryQuadratic K) (p : FramedMark m) (i : Fin 4) : ℂ :=
  varyingPeriodValues (cmFramedPeriod hK p)
    (cmRepresentativeInput cmFramedSlots p 2) (cmRepresentativeInput cmFramedSlots p 3) i

/-- Arithmetic Frobenius on the full four-component analytic chart. -/
structure ChartLaw (hK : ImaginaryQuadratic K) (C : ClassFieldTheory K) (m : Modulus K) : Prop where
  mem : ∀ (p : FramedMark m) (i : Fin 4), chartValue hK p i ∈ C.rayField m
  action : ∀ (A : PrimeTo m) (p q : FramedMark m), (cmFramedPointProgram K).Acts m A p q →
    ∀ i, (C.artin m A ⟨chartValue hK p i, mem p i⟩ : ℂ) = chartValue hK q i

/-- Congruences at prime norms for all coordinates at a mark; the bound may depend on the mark. -/
def ChartReduction (hK : ImaginaryQuadratic K) (m : Modulus K) : Prop :=
  ∀ (p : FramedMark m), ∃ N : ℕ, ∀ (P : PrimeTo m), P.val.absNorm.Prime → N < P.val.absNorm →
    ∀ (q : FramedMark m), q.val.1 0 = p.val.1 0 →
      q.val.2 0 = p.val.2 0 / (P.val : Fractional K) →
      ∀ V : ValuationSubring ℂ, Centered V P.val → ∀ i : Fin 4,
        V.valuation (chartValue hK q i - (chartValue hK p i) ^ P.val.absNorm) < 1

end TorsionFields.Combined
