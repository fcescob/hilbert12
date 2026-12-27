import Research.Geometry.OrdinaryAffineData
import Research.Geometry.OrdinaryWittDiskTaylor
import Research.Geometry.WittSection
import Research.Geometry.TwistedDisk
import Research.Geometry.OpenDisk

/-! The pointed semilinear formal disk of an ordinary finite-field point. -/
noncomputable section
namespace TorsionFields.Geometry.Disk.OrdinaryAffineData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {π : X ⟶ Spec (.of ℤ_[p])}
  [LocallyOfFiniteType π] {f : X ⟶ X} (G : OrdinaryAffineData π f)
  (h : Reduces π f (p : ℤ_[p]) p)

local notation "𝒲" => WittVector p G.k
local notation "i₀" => WittDVR.padicHom p G.k
local notation "σ₀" => WittVector.frobeniusEquiv p G.k
local notation "hi₀" => RingHom.ext (WittDVR.frobenius_padicHom p G.k)
local notation "pr₁" => pullback.fst π (sp i₀)
local notation "pr₂" => pullback.snd π (sp i₀)
local notation "φ₀" => h.twist i₀ σ₀ hi₀

/-- Lift the chosen point and the one-step Frobenius simultaneously. The
coordinates are translated by their values on the entire lifted section, and
the period in the resulting disk is the degree of the chosen residue field. -/
theorem exists_ordinaryWittDisk (hs : G.point (closedPoint G.k) ∈ π.smoothLocus) :
    letI := LocallyOfFiniteType.isLocallyNoetherian pr₂
    ∃ (z : Spec (.of 𝒲) ⟶ pullback π (sp i₀)) (hz : z ≫ pr₂ = 𝟙 _)
      (hy : φ₀ (z (closedPoint 𝒲)) = z (closedPoint 𝒲))
      (D : OpenDisk p 𝒲 (Fin G.n)) (C : Chart pr₂ (z (closedPoint 𝒲)) (Fin G.n)),
      sp WittVector.constantCoeff ≫ z ≫ pr₁ = G.point ∧
      z ≫ φ₀ = sp (σ₀).toRingHom ≫ z ∧
      C.pointEquiv 𝒲 (CenteredPoint.ofSection 𝒲 hz rfl) = 0 ∧
      D.σ = σ₀ ∧ D.φ = C.twistedEnd φ₀ hy ∧ Nat.card G.k = p ^ D.a := by
  have := LocallyOfFiniteType.isLocallyNoetherian pr₂
  obtain ⟨u, hu, hr, huf⟩ := h.exists_wittSection (y := G.point) (by rw [sp_comp, G.point_over]) hs
  let z := pullback.lift u (𝟙 _) (hu.trans (Category.id_comp _).symm)
  have hz : z ≫ pr₂ = 𝟙 _ := pullback.lift_snd ..
  have hzu : z ≫ pr₁ = u := pullback.lift_fst ..
  have hred : sp WittVector.constantCoeff ≫ z ≫ pr₁ = G.point := by rw [hzu, hr]
  have hfix : z ≫ φ₀ = sp (σ₀).toRingHom ≫ z := by
    apply pullback.hom_ext
    · rw [Category.assoc, h.twist_fst, ← Category.assoc, hzu, huf, Category.assoc, hzu]
    · rw [Category.assoc, h.twist_snd, ← Category.assoc, hz, Category.id_comp,
        Category.assoc, hz, Category.comp_id]
  have hp := WittDVR.maximalIdeal_eq p G.k
  have hσ := WittDVR.residue_frobenius p G.k
  let y := z (closedPoint 𝒲)
  have hy : φ₀ y = y := h.twist_fixed i₀ σ₀ hi₀ hp hσ
    (congrArg (fun m : Spec (.of 𝒲) ⟶ Spec (.of 𝒲) ↦ m (closedPoint 𝒲)) hz)
  have := IsLocalHom.of_surjective (WittVector.constantCoeff : 𝒲 →+* G.k)
    (WittVector.constantCoeff_surjective p)
  have hm : pr₁ y ∈ G.W := by
    have he := congrArg (fun m : Spec (.of G.k) ⟶ X ↦ m (closedPoint G.k)) hred
    change pr₁ (z (PrimeSpectrum.comap WittVector.constantCoeff (closedPoint G.k))) = _ at he
    rw [comap_closedPoint] at he
    exact he.symm ▸ G.point_mem
  let := (Spec.preimage (G.hW.fromSpec ≫ π)).hom.toAlgebra
  obtain ⟨C, hzero, hC⟩ := exists_wittChart_of_formallyEtale π i₀ G.hW rfl G.s G.b G.hb G.etale hz hm
  obtain ⟨A, hA, hlin⟩ := G.exists_ordinary_linear hz rfl WittVector.constantCoeff hred
    (h.twist_fst i₀ σ₀ hi₀) (h.twist_snd i₀ σ₀ hi₀) hy C hzero hm hC
  let := Fintype.ofFinite G.k
  obtain ⟨a, -, ha⟩ := FiniteField.card G.k p
  have hcard : Nat.card G.k = p ^ (a : ℕ) := Nat.card_eq_fintype_card.trans ha
  -- `OpenDisk` uses classical equality on its abstract index type.
  have hunit := congrArg (fun d : DecidableEq (Fin G.n) ↦ letI := d; IsUnit A)
    (Subsingleton.elim (instDecidableEqFin G.n) (Classical.typeDecidableEq _))
  let D : OpenDisk p 𝒲 (Fin G.n) := {
    hp := hp
    σ := σ₀
    hσ := hσ
    a := a
    pos := a.pos
    period := WittDVR.frobenius_pow p G.k hcard
    φ := C.twistedEnd φ₀ hy
    scalar := C.twistedEnd_scalar (h.twist_snd i₀ σ₀ hi₀) hy
    frob := C.twistedEnd_frob h i₀ σ₀ hi₀ hp hσ hy
    center := C.twistedEnd_center hz rfl hzero hfix hy
    A := A
    ordinary := hunit.mp hA
    linear := hlin }
  exact ⟨z, hz, hy, D, C, hred, hfix, hzero, rfl, rfl, hcard⟩

#print axioms exists_ordinaryWittDisk
end TorsionFields.Geometry.Disk.OrdinaryAffineData
