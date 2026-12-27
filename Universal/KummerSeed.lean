import Universal.ShortTransfer

noncomputable section
namespace TorsionFields.Budget
open DivisionFrobenius DivisionFrobenius.Character29 DivisionFrobenius.Families
open scoped Classical

private lemma transfer_coe {G F : Type} [Group G] [Field F] {H : Subgroup G} [H.FiniteIndex]
    (i : F →+* ℂ) (φ : H →* Fˣ) (ψ : H →* ℂˣ) (h : ∀ a, i (φ a : F) = (ψ a : ℂ))
    (g : G) : i (φ.transfer g : F) = (ψ.transfer g : ℂ) := by
  rw [MonoidHom.transfer_def φ default, MonoidHom.transfer_def ψ default]
  simp only [Subgroup.leftTransversals.diff, Units.coe_prod, map_prod, h]

/-- The powers of the chosen roots transform equivariantly: on the designated
component the two lifts differ by an element fixing the radicand. -/
private lemma perm_power {K M : Type} [Field K] [Field M] [Algebra K M] {ℓ : ℕ}
    (c : Gal(M/K) →* (ZMod ℓ)ˣ) (d : DigitArray.Div ℓ) (x : M)
    (hx : ∀ g ∈ H c d, g x = x) (s : (ZMod d.val)ˣ → Gal(M/K))
    (hs : ∀ w, w ∈ Delta c d → cycD c d (s w) = w) (a : (ZMod d.val)ˣ → M)
    (ha : ∀ w, w ∈ Delta c d → a w ^ d.val = s w x)
    (ha' : ∀ w, w ∉ Delta c d → a w ^ d.val = 1) (σ : Gal(M/K)) (w : (ZMod d.val)ˣ) :
    σ (a w ^ d.val) = a (cycD c d σ * w) ^ d.val := by
  let t := cycD c d σ
  have ht : t ∈ Delta c d := ⟨σ, rfl⟩
  by_cases hw : w ∈ Delta c d
  · have htw : t * w ∈ Delta c d := mul_mem ht hw
    have hg : (s (t * w))⁻¹ * (σ * s w) ∈ H c d := by
      rw [H, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hs _ htw, hs _ hw]
      exact inv_mul_cancel _
    rw [ha w hw, ha _ htw]
    calc σ (s w x) = (s (t * w) * ((s (t * w))⁻¹ * (σ * s w))) x := by
            rw [mul_inv_cancel_left]; rfl
      _ = _ := by rw [AlgEquiv.mul_apply, hx _ hg]
  · have htw : t * w ∉ Delta c d := fun h => hw (by simpa using mul_mem (inv_mem ht) h)
    rw [ha' w hw, ha' _ htw, map_one]

private lemma phase_of_product {m : ℕ} [NeZero m] (a : (ZMod m)ˣ → ℂ) (ha : ∀ w, a w ≠ 0)
    (σ : RingAut ℂ) (b : ℂ)
    (h : ∏ w, σ (a w) ^ ((cyc m σ * w)⁻¹.val).val = b * ∏ w, a w ^ w⁻¹.val.val) :
    phaseOf a σ = b := by
  rw [phaseOf, div_eq_iff (circularR_ne_zero ha 1)]
  simp only [Hilbert12.Circular.R, map_prod, map_pow, one_mul, ← Units.val_mul, ← mul_inv]
  exact h

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {n r T : ℕ}

private lemma reduced_multiplier (d : DigitArray.Div (len n)) (σ : Gal(ℂ/K)) :
    cycD (family (K := K) n).cyc d (σ.restrictNormal (Kb K)) = cyc d.val σ.toRingEquiv := by
  apply Units.ext
  change ZMod.castHom d.dvd (ZMod d.val)
    ((family (K := K) n).cyc (σ.restrictNormal (Kb K))).val = _
  rw [Transfer.multiplier, Transfer.cyc_red]

/-- Use the small eigenvector on the primitive component containing the principal
root of unity and the constant root `1` elsewhere. Its phase is the transfer. -/
theorem seed_of_kbar_eigen (d : DigitArray.Div (len n)) (hd : 2 < d.val) (hr : d.val ≤ r)
    (hT : 0 < T) (ψ : Kernel K n d →* ℂˣ) (hψ : ∀ h, ψ h ^ d.val = 1)
    (he : KbarEigen d r T ψ) :
    ∃ s : Seed K r T, ∀ σ : Gal(ℂ/K),
      phaseOf s.root σ.toRingEquiv = (ψ.transfer (σ.restrictNormal (Kb K)) : ℂ) := by
  obtain ⟨z, hz, hi, hb, heig⟩ := he
  let i := (algebraicClosure K ℂ).val.toRingHom
  let F := family (K := K) n
  have hfix : ∀ g ∈ H F.cyc d, g (z ^ d.val) = z ^ d.val := by
    intro g hg
    apply i.injective
    have heg : i (g z) = (ψ ⟨g, hg⟩ : ℂ) * i z := heig ⟨g, hg⟩
    rw [map_pow, map_pow, map_pow, heg, mul_pow, ← Units.val_pow_eq_pow_val, hψ,
      Units.val_one, one_mul]
  let φ := kummer F.cyc F.primitive F.cyc_spec d z hz hfix
  have hφ (h : Kernel K n d) : i (φ h : Kb K) = (ψ h : ℂ) := by
    change i (h.val z / z) = _
    rw [map_div₀, div_eq_iff ((map_ne_zero i).mpr hz)]
    exact heig h
  let s := Function.invFun (cycD F.cyc d)
  have hs : ∀ w, w ∈ Delta F.cyc d → cycD F.cyc d (s w) = w :=
    fun _ hw => Function.invFun_eq (MonoidHom.mem_range.mp hw)
  let a : (ZMod d.val)ˣ → Kb K := fun w => if w ∈ Delta F.cyc d then s w z else 1
  have ha (w) (hw : w ∈ Delta F.cyc d) : a w ^ d.val = s w (z ^ d.val) := by
    rw [show a w = s w z from ite_eq_left hw, map_pow]
  have ha' (w) (hw : w ∉ Delta F.cyc d) : a w ^ d.val = 1 := by
    rw [show a w = 1 from ite_eq_right hw, one_pow]
  have h0 (w) : i (a w) ≠ 0 := by
    apply (map_ne_zero i).mpr
    unfold a
    split
    · exact (map_ne_zero _).mpr hz
    · exact one_ne_zero
  have comm (σ : Gal(ℂ/K)) (y : Kb K) : i (σ.restrictNormal (Kb K) y) = σ (i y) :=
    Transfer.restrict_coe σ y
  refine ⟨⟨d.val, hd, hr, fun w => i (a w), h0, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    apply map_isIntegral_int i
    unfold a
    split
    · exact map_isIntegral_int (s w) hi
    · exact isIntegral_one
  · intro τ w
    unfold a
    split
    · exact hb ((τ.toRingHom.comp i).comp (s w).toRingEquiv.toRingHom)
    · rw [map_one, map_one, norm_one]
      exact_mod_cast (show 1 ≤ r * T from Nat.mul_pos (by omega) hT)
  · intro σ w
    rw [← map_pow i, ← comm, perm_power F.cyc d _ hfix s hs a ha ha', map_pow i,
      reduced_multiplier]
  · intro σ
    apply phase_of_product (fun w => i (a w)) h0 σ.toRingEquiv
    have hp := congrArg i (prod_div_eq F.cyc F.primitive F.cyc_spec d z hz hfix s hs
      a ha ha' (σ.restrictNormal (Kb K)))
    rw [map_mul, transfer_coe i φ ψ hφ] at hp
    simp only [map_prod, map_pow, comm] at hp
    rw [← reduced_multiplier d σ]
    exact hp

end TorsionFields.Budget
