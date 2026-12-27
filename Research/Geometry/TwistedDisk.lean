import Research.Geometry.TwistedDiskBase
import Research.Geometry.TwistedDiskChart

/-! From the arithmetic Frobenius on a base change to the semilinear
Frobenius on its pointed formal disk. The base homomorphism `i` may in
particular be the inclusion of the p-adic integers into an unramified DVR. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison

variable {R O : Type} [CommRing R] [CommRing O] {X : Scheme.{0}}
  {π : X ⟶ Spec (.of R)} {f : X ⟶ X} {p a : ℕ}
  (h : Reduces π f (p : R) p) (i : R →+* O) (σ : O ≃+* O) (hi : σ.toRingHom.comp i = i)
local notation "S" => pullback π (sp i)
local notation "pr₁" => pullback.fst π (sp i)
local notation "pr₂" => pullback.snd π (sp i)
local notation "φ" => h.twist i σ hi

namespace Reduces
variable [IsLocalRing O] (hp : maximalIdeal O = Ideal.span {(p : O)})
  (hσ : ∀ b, residue O (σ b) = residue O b ^ p)
include hp hσ

/-- The arithmetic Frobenius identity on the stalk is modulo `p` itself,
not just modulo the radical of the special fiber. -/
theorem twist_loop_congr {y : ↥S} (hy : φ y = y) (r : (S).presheaf.stalk y) :
    loop φ y hy r - r ^ p ∈ Ideal.span {(p : (S).presheaf.stalk y)} := by
  let A := (S).presheaf.stalk y
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  let e := (S).fromSpecStalk y
  have hq : (q.comp (stalkBase pr₂ y)) (p : O) = 0 := by
    rw [RingHom.comp_apply, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨F, hF, hP⟩ := h.twist_affine i σ hi hp hσ _ hq (sp q ≫ e) (by
    rw [Category.assoc, sp_comp, sp_stalkBase])
  have he : q.comp (loop φ y hy) = F.comp q := by
    apply sp_inj
    rw [← cancel_mono ((S).fromSpecStalk y), sp_comp, sp_comp, Category.assoc,
      loop_fromSpecStalk, Category.assoc]
    rwa [Category.assoc] at hP
  exact Ideal.Quotient.eq.mp ((RingHom.congr_fun he r).trans ((hF _).trans (map_pow q r _).symm))

/-- A section fixed by the untwisted return is already equivariant for
the one-step arithmetic Frobenius. This uses contraction only once, for
uniqueness of the return's fixed lift in its residue disk. -/
theorem twist_section_of_pow [IsAdicComplete (maximalIdeal O) O]
    (hper : σ.toRingHom ^ a = 1) (hq : 1 < p ^ a) {z : Spec (.of O) ⟶ S}
    (hz : z ≫ pr₂ = 𝟙 _) (hzf : z ≫ End.of φ ^ a = z) :
    z ≫ φ = sp σ.toRingHom ≫ z := by
  let w := sp σ.symm.toRingHom ≫ z ≫ φ
  have inv : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id O :=
    RingHom.ext fun x => σ.symm_apply_apply x
  have hw : w ≫ pr₂ = 𝟙 _ := by
    dsimp only [w]
    rw [Category.assoc, Category.assoc, h.twist_snd, ← Category.assoc z, hz,
      Category.id_comp, ← sp_comp, inv]
    exact Spec.map_id _
  have hcomm : φ ≫ End.of φ ^ a = (End.of φ ^ a) ≫ φ := by
    exact (pow_succ (End.of φ) a).symm.trans (pow_succ' (End.of φ) a)
  have hwf : w ≫ End.of φ ^ a = w := by
    dsimp only [w]
    rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc z, hzf]
  have hwz : w (closedPoint O) = z (closedPoint O) := by
    have := IsLocalHom.of_surjective σ.symm.toRingHom σ.symm.surjective
    change φ (z (PrimeSpectrum.comap σ.symm.toRingHom (closedPoint O))) = _
    rw [comap_closedPoint]
    exact h.twist_fixed i σ hi hp hσ (congrArg
      (fun m : Spec (.of O) ⟶ Spec (.of O) => m (closedPoint O)) hz)
  have heq : w = z := ((h.twist_pow_reduces i σ hi hp hσ hper).existsUnique_fixed_section_point
    (by rw [hp]; exact Ideal.mem_span_singleton_self _) hq hz).unique ⟨hw, hwf, hwz⟩ ⟨hz, hzf, rfl⟩
  have inv' : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id O :=
    RingHom.ext fun x => σ.apply_symm_apply x
  have hw' := congrArg (sp σ.toRingHom ≫ ·) heq
  dsimp only [w] at hw'
  rwa [← Category.assoc, ← sp_comp, inv', show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _,
    Category.id_comp] at hw'
end Reduces

namespace Chart
variable {J : Type*} {y : ↥(pullback π (sp i))} (C : Chart (pullback.snd π (sp i)) y J)

/-- All functions in the formal chart satisfy the Frobenius congruence. -/
theorem twistedEnd_frob [IsLocalRing O] [IsNoetherianRing ((S).presheaf.stalk y)]
    (hp : maximalIdeal O = Ideal.span {(p : O)})
    (hσ : ∀ b, residue O (σ b) = residue O b ^ p) (hy : φ y = y) (t : MvPowerSeries J O) :
    C.twistedEnd φ hy t - t ^ p ∈ Ideal.span {(p : MvPowerSeries J O)} := by
  have hd := map_dvd C.ringEquiv (Ideal.mem_span_singleton.mp (map_frobenius
    (h.twist_loop_congr i σ hi hp hσ hy) (C.ringEquiv.symm t)))
  rw [map_natCast, map_natCast, map_sub, map_pow, RingEquiv.apply_symm_apply] at hd
  exact Ideal.mem_span_singleton.mpr hd

/-- The chart of the base change of `f^a`, in any presentation satisfying
the two projection identities, is the `a`th power of the semilinear action. -/
theorem twistedEnd_pow_untwisted (hy : φ y = y) (hper : σ.toRingHom ^ a = 1)
    {g : S ⟶ S} (h₁ : g ≫ pr₁ = pr₁ ≫ End.of f ^ a) (h₂ : g ≫ pr₂ = pr₂) (hg : g y = y) :
    C.twistedEnd φ hy ^ a = (C.coordEnd h₂ hg).toRingHom :=
  C.twistedEnd_pow_coordEnd φ hy (h.twist_pow_eq i σ hi hper h₁ h₂) h₂ hg
end Chart

#print axioms Reduces.twist_loop_congr
#print axioms Reduces.twist_section_of_pow
#print axioms Chart.twistedEnd_frob
#print axioms Chart.twistedEnd_pow_untwisted
end TorsionFields.Geometry.Disk
