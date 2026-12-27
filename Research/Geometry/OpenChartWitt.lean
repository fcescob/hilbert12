import Research.Geometry.OpenChart
import Research.Geometry.OpenSpecial
import Research.Geometry.OrdinaryWittDisk
import Mathlib.RingTheory.Flat.TorsionFree

/-! Ordinary charts on arbitrary arithmetic models. First base change to
the p-adic integers and choose an ordinary point of finite residue degree.
Over its Witt ring, the untwisted return is the required ideal action. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReturnComparison Disk

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

private lemma flat_coefficient_map {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (j : 𝓞 K →+* O) : Function.Injective j ∧ Flat (sp j) := by
  have hj : Function.Injective j := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := ℤ)
    let c := j.comp (algebraMap ℤ (𝓞 K))
    exact (RingHom.injective_iff_ker_eq_bot c).mp c.injective_int
  let := j.toAlgebra
  have : Module.IsTorsionFree (𝓞 K) O := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  exact ⟨hj, Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (inferInstanceAs (Module.Flat (𝓞 K) O)))⟩

private lemma section_fixed_of_twist {O : Type} [CommRing O] {S : Scheme.{0}}
    {z : Spec (.of O) ⟶ S} {φ : S ⟶ S} {σ : O →+* O}
    (hz : z ≫ φ = sp σ ≫ z) {a : ℕ} (hper : σ ^ a = 1) : z ≫ End.of φ ^ a = z := by
  have he (n : ℕ) : z ≫ End.of φ ^ n = sp (σ ^ n) ≫ z := by
    induction n with
    | zero =>
      rw [pow_zero, End.one_def, Category.comp_id, pow_zero, RingHom.one_def,
        show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _, Category.id_comp]
    | succ n ih =>
      rw [pow_succ', End.mul_def, ← Category.assoc, ih, Category.assoc, hz,
        ← Category.assoc, ← sp_comp, pow_succ, RingHom.mul_def]
  rw [he, hper, RingHom.one_def, show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _,
    Category.id_comp]

variable (v : Place K) {p : ℕ} [Fact p.Prime] (g : Spec (.of ℤ_[p]) ⟶ Base K)
local notation "π₀" => pullback.snd Y.π g
local notation "q₀" => pullback.fst Y.π g
local notation "f₀" => Y.baseEnd g (primeId v)

private lemma baseEnd_prime_pow (n : ℕ) :
    Y.baseEnd g (primeId v ^ n) = End.of f₀ ^ n := by
  induction n with
  | zero => rw [pow_zero, Y.baseEnd_one, pow_zero, End.one_def]
  | succ n ih => rw [pow_succ, Y.baseEnd_mul, ih, pow_succ', End.mul_def]

section Ordinary
variable (G : OrdinaryAffineData (pullback.snd Y.π g) (Y.baseEnd g (primeId v)))
local notation "𝒲" => WittVector p G.k
local notation "i₀" => WittDVR.padicHom p G.k
local notation "σ₀" => WittVector.frobeniusEquiv p G.k
local notation "π₁" => pullback.snd π₀ (sp i₀)
local notation "q₁" => pullback.fst π₀ (sp i₀)

/-- The arithmetic point of the resulting chart is precisely the image of
the chosen ordinary point, not just a point on the same component. -/
private theorem openChart_of_ordinaryWittDisk
    (hg : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩)
    (h : Reduces π₀ f₀ (p : ℤ_[p]) p) (hs : G.point (closedPoint G.k) ∈ (π₀).smoothLocus) :
    ∃ C : Y.OpenChart v p 𝒲 (Fin G.n),
      C.q C.y = q₀ (G.point (closedPoint G.k)) ∧ C.D.σ = σ₀ := by
  have := LocallyOfFiniteType.isLocallyNoetherian π₁
  obtain ⟨z, hz, hy, D, B, hred, hfix, hzero, hσ, hφ, -⟩ := G.exists_ordinaryWittDisk h hs
  let j : 𝓞 K →+* 𝒲 := (Spec.preimage (sp i₀ ≫ g)).hom
  have hj : sp j = sp i₀ ≫ g := Spec.map_preimage _
  have hcenter : sp j (closedPoint 𝒲) = ⟨v.asIdeal, inferInstance⟩ := by
    rw [hj]
    change g (PrimeSpectrum.comap i₀ (closedPoint 𝒲)) = _
    rwa [comap_closedPoint]
  have hpb : IsPullback (q₁ ≫ q₀) π₁ Y.π (sp j) := by
    rw [hj]
    exact (IsPullback.of_hasPullback π₀ (sp i₀)).paste_horiz (.of_hasPullback Y.π g)
  obtain ⟨hinj, hflat⟩ := flat_coefficient_map j
  have : Flat (q₁ ≫ q₀) := MorphismProperty.of_isPullback (P := @Flat) hpb.flip hflat
  let u (b : Id K) := pullback.lift (q₁ ≫ Y.baseEnd g b) π₁ (by
    rw [Category.assoc, Y.baseEnd_snd, pullback.condition])
  have hu (b : Id K) : u b ≫ q₁ = q₁ ≫ Y.baseEnd g b := pullback.lift_fst ..
  have huπ (b : Id K) : u b ≫ π₁ = π₁ := pullback.lift_snd ..
  have huq (b : Id K) : u b ≫ q₁ ≫ q₀ = (q₁ ≫ q₀) ≫ Y.ψ b := by
    rw [← Category.assoc, hu, Category.assoc, Y.baseEnd_fst, Category.assoc]
  have hper : (σ₀).toRingHom ^ D.a = 1 := by rw [← hσ]; exact D.period
  have hd : u (primeId v ^ D.a) ≫ q₁ = q₁ ≫ End.of f₀ ^ D.a := by
    rw [hu, Y.baseEnd_prime_pow]
  have he := h.twist_pow_eq i₀ σ₀ (RingHom.ext (WittDVR.frobenius_padicHom p G.k))
    hper hd (huπ _)
  have hz' : z ≫ u (primeId v ^ D.a) = z := by
    rw [← he]
    exact section_fixed_of_twist hfix hper
  have hpow : (B.coordEnd (huπ _) (fixed_reduction hz' rfl)).toRingHom = D.f := by
    rw [OpenDisk.f, hφ]
    exact (B.twistedEnd_pow_coordEnd _ hy he (huπ _) (fixed_reduction hz' rfl)).symm
  refine ⟨⟨_, π₁, q₁ ≫ q₀, j, hinj, hcenter, hpb, z, hz, B, hzero, u, huq, huπ, D, hz', hpow⟩,
    ?_, hσ⟩
  have := IsLocalHom.of_surjective (WittVector.constantCoeff : 𝒲 →+* G.k)
    (WittVector.constantCoeff_surjective p)
  have hr := congrArg (fun m : Spec (.of G.k) ⟶ pullback Y.π g => m (closedPoint G.k)) hred
  change q₁ (z (PrimeSpectrum.comap WittVector.constantCoeff (closedPoint G.k))) = _ at hr
  rw [comap_closedPoint] at hr
  exact congrArg q₀ hr
end Ordinary

/-- A smooth open meeting this special fiber admits an ordinary chart over
a finite unramified extension. The model need not be proper. -/
theorem exists_openChart_witt (hv : norm v = p) (g : Spec (.of ℤ_[p]) ⟶ Base K)
    (hg : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩) {U : Y.X.Opens}
    (hs : Smooth (U.ι ≫ Y.π)) (hz : ∃ y ∈ U, Y.π y = ⟨v.asIdeal, inferInstance⟩) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (n : ℕ)
      (C : Y.OpenChart v p (WittVector p k) (Fin n)),
      C.q C.y ∈ U ∧ C.D.σ = WittVector.frobeniusEquiv p k := by
  let V := pullback.fst Y.π g ⁻¹ᵁ U
  obtain ⟨hV, y, hy, hyπ⟩ := Y.smooth_open_special_pullback hs hz g hg
  have hcard : Nat.card (ResidueField ℤ_[p]) = norm v ^ 1 := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod, hv, pow_one]
  have h : Reduces (pullback.snd Y.π g) (Y.baseEnd g (primeId v)) (p : ℤ_[p]) p := by
    simpa only [pow_one, hv] using baseEnd_reduces_of_closedPoint Y v g hg
      PadicInt.maximalIdeal_eq_span_p hcard (one_dvd 1)
  obtain ⟨G, hG, _⟩ := h.exists_ordinaryAffineData V hy hyπ
  have hm : G.point (closedPoint G.k) ∈ V := hG (G.le G.point_mem)
  have hsm : G.point (closedPoint G.k) ∈ (pullback.snd Y.π g).smoothLocus := by
    obtain ⟨x, hx⟩ := V.range_ι.ge hm
    rw [← hx, ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Hom.smoothLocus_eq_top]
    exact Set.mem_univ _
  obtain ⟨C, hC, hσ⟩ := Y.openChart_of_ordinaryWittDisk v g G hg h hsm
  exact ⟨G.k, G.field, G.finite, G.char, G.n, C, hC.symm ▸ hm, hσ⟩

#print axioms exists_openChart_witt
end TorsionFields.Geometry.Model
