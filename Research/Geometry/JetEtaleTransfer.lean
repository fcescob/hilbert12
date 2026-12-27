import Research.Geometry.JetEtaleTransferApprox
import Mathlib.RingTheory.Filtration

/-! Transfer of integral jet convergence along a map that is formally
unramified at the generic section. No étaleness is needed on the special
fiber. A denominator invertible generically can lose integral precision. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing Filter Rigidity.InverseSpectrum

variable {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
  {p : PrimeSpectrum R} {q : PrimeSpectrum T}

lemma map_mem_genericJetIdeal (h : T →+* R) (hq : q.asIdeal = p.asIdeal.comap h)
    {n : ℕ} {x : T} (hx : x ∈ genericJetIdeal q n) : h x ∈ genericJetIdeal p n := by
  obtain ⟨s, hs, hsx⟩ := (mem_genericJetIdeal_iff_exists q n x).mp hx
  refine (mem_genericJetIdeal_iff_exists p n _).mpr ⟨h s, ?_, ?_⟩
  · rwa [Ideal.mem_primeCompl_iff, ← Ideal.mem_comap, ← hq, ← Ideal.mem_primeCompl_iff]
  · rw [← map_mul]
    exact (Ideal.pow_right_mono hq.le n).trans (Ideal.le_comap_pow h n) hsx

private lemma cancel_genericJetIdeal {s x : R} (hs : s ∉ p.asIdeal) {n : ℕ}
    (hx : s * x ∈ genericJetIdeal p n) : x ∈ genericJetIdeal p n := by
  obtain ⟨b, hb, hbx⟩ := (mem_genericJetIdeal_iff_exists p n _).mp hx
  refine (mem_genericJetIdeal_iff_exists p n _).mpr
    ⟨b * s, p.asIdeal.primeCompl.mul_mem hb hs, ?_⟩
  rwa [mul_assoc]

variable [IsLocalRing R] [IsNoetherianRing R]

/-- Artin–Rees for the image of multiplication by `s` in a generic jet
quotient. The precision loss is uniform in the desired precision `k`. -/
theorem genericJet_cancel_precision (p : PrimeSpectrum R) (j : ℕ) {s : R} (hs : s ∉ p.asIdeal) :
    ∃ c : ℕ, ∀ (k : ℕ) (x : R), s * x ∈ genericJetIdeal p j ⊔ maximalIdeal R ^ (k + c) →
      x ∈ genericJetIdeal p j ⊔ maximalIdeal R ^ k := by
  let I := genericJetIdeal p j
  let J := I ⊔ Ideal.span {s}
  obtain ⟨c, hc⟩ := (maximalIdeal R).exists_pow_inf_eq_pow_smul J
  refine ⟨c, fun k x hx => ?_⟩
  have har := hc (k + c) (Nat.le_add_left _ _)
  simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at har
  have hle : maximalIdeal R ^ (k + c) ⊓ J ≤ I ⊔ maximalIdeal R ^ k * Ideal.span {s} := by
    rw [har]
    refine (Ideal.mul_mono_right (show maximalIdeal R ^ c ⊓ J ≤ J from inf_le_right)).trans ?_
    rw [show J = I ⊔ Ideal.span {s} from rfl, Ideal.mul_sup]
    exact sup_le_sup_right Ideal.mul_le_right _
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  have hbJ : b ∈ J := by
    have h : s * x ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right s x))
    rw [← hab] at h
    exact (J.add_mem_iff_right (Ideal.mem_sup_left ha)).mp h
  obtain ⟨d, hd, t, ht, hdt⟩ := Submodule.mem_sup.mp (hle (Ideal.mem_inf.mpr ⟨hb, hbJ⟩))
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  refine Submodule.mem_sup.mpr ⟨x - z, cancel_genericJetIdeal hs ?_, z, hz, sub_add_cancel ..⟩
  rw [mul_sub, ← hab, ← hdt, mul_comm z s, ← add_assoc, add_sub_cancel_right]
  exact I.add_mem ha hd

variable [IsLocalRing T] [Finite (ResidueField R)] {ι : Type*} {l : Filter ι}
  {u : ι → R →+* R} {v : ι → T →+* T}

/-- A map of sections lifts convergence of all jets from the target to
its preimage. Only the generic localized map must be formally unramified.
Here `e` is the source section, `e.comp h` the target section, and `σ` its
coefficient map. Section fixation and commutation are needed only on a tail. -/
theorem jetsTendstoId_of_formallyUnramified [Nontrivial O]
    (e : R →+* O) (h : T →+* R) (σ : O →+* T)
    (hp : p.asIdeal = RingHom.ker e) (hq : q.asIdeal = p.asIdeal.comap h)
    (hs : (e.comp h).comp σ = RingHom.id O)
    (hu : (Localization.localRingHom q.asIdeal p.asIdeal h hq).FormallyUnramified)
    (he : ∀ᶠ i in l, e.comp (u i) = e)
    (hc : ∀ᶠ i in l, (u i).comp h = h.comp (v i))
    (hv : JetsTendstoId q l v) : JetsTendstoId p l u := by
  have := IsLocalHom.of_surjective (e.comp h) (fun c => ⟨σ c, RingHom.congr_fun hs c⟩)
  have : IsLocalHom h := ⟨fun x hx => isUnit_of_map_unit (e.comp h) x (hx.map e)⟩
  apply jetsTendstoId_iff_pointwise.mpr
  intro j k x
  obtain ⟨s, hs', t, hx⟩ := approximate_genericJet_of_formallyUnramified e h σ hp hq hs hu j x
  have hsp : h s ∉ p.asIdeal := by rwa [← Ideal.mem_comap, ← hq]
  obtain ⟨c, hcancel⟩ := genericJet_cancel_precision p j hsp
  let J := genericJetIdeal p j ⊔ maximalIdeal R ^ (k + c)
  let π := Ideal.Quotient.mk J
  filter_upwards [he, hc, hv j (k + c)] with i hi hcomm hi'
  have hpi : p.asIdeal = p.asIdeal.comap (u i) := by
    ext r
    rw [Ideal.mem_comap, hp, RingHom.mem_ker, RingHom.mem_ker,
      show e (u i r) = e r from RingHom.congr_fun hi r]
  have hfix (a : T) : π (u i (h a)) = π (h a) := by
    rw [show u i (h a) = h (v i a) from RingHom.congr_fun hcomm a]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have hm := Ideal.mem_map_of_mem h (hi' a)
    rw [Ideal.map_sup, Ideal.map_pow] at hm
    have hle : (genericJetIdeal q j).map h ≤ genericJetIdeal p j :=
      Ideal.map_le_iff_le_comap.mpr fun _ hy => map_mem_genericJetIdeal h hq hy
    exact sup_le_sup hle (Ideal.pow_right_mono (map_maximalIdeal_le h) _) hm
  have heq : π (h s * x) = π (h t) := Ideal.Quotient.eq.mpr (Ideal.mem_sup_left hx)
  have heq' : π (u i (h s * x)) = π (u i (h t)) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_sup_left (map_mem_genericJetIdeal (u i) hpi hx)
  rw [map_mul (u i), map_mul π, hfix, hfix] at heq'
  apply hcancel k
  change h s * (u i x - x) ∈ J
  rw [mul_sub, ← Ideal.Quotient.eq, map_mul π, heq', heq]

#print axioms genericJet_cancel_precision
#print axioms jetsTendstoId_of_formallyUnramified
end TorsionFields.Geometry.Disk
