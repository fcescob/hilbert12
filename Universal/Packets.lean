import Universal.SeedToPacket
import Universal.BlockBudget
import Universal.RoundedCoords
import Universal.RoundedTarget
import Universal.GridCoordinate
import Universal.DiscriminantBasis
import Universal.LagrangeMass
import Universal.ShortCoordinate

noncomputable section
namespace TorsionFields.Budget
open NumberField Complex Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {r T J : ℕ} {χ : Gal(ℂ/K) → ℂ}

omit [NumberField K] in
lemma Seed.real_phase (s : Seed K r T) {v : K →+* ℝ} {σ : Gal(ℂ/K)} (h : realAction K v σ) :
    phaseOf s.root σ.toRingEquiv = 1 := by
  obtain ⟨t,_,ht⟩ := h
  exact phaseOf_conjugation s.lo.le _ t ht s.nz (s.perm σ) (fun h => (s.lo.ne' h).elim)

/-- The extra factor 2 in the constant polynomial is precisely the unnormalized DFT. -/
private theorem quadratic_packet {b : K} {z : ℂ} (hr : 2 ≤ r) (hb : b ≠ 0)
    (hz : z^2 = algebraMap K ℂ b) (hi : IsIntegral ℤ z)
    (hout : ∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r:ℝ)*T)
    (hp : ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v b) :
    ∃ p : Packet x r T, ∀ σ : Gal(ℂ/K), phaseOf p.root σ.toRingEquiv = σ z / z := by
  have hbi : IsIntegral ℤ b := isIntegral_algebraMap_iff.mp (by rw [← hz]; exact hi.pow _)
  refine ⟨⟨2, le_rfl, hr, C (2*b), ?_, ?_, ?_, fun _ => z, ?_⟩, fun σ => phaseOf_two z σ.toRingEquiv⟩
  · intro j
    rw [coeff_C]
    split
    · exact (show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (R := ℤ) (B := K) 2).mul hbi
    · exact isIntegral_zero
  · intro φ t _
    rw [eval₂_C,map_mul,map_ofNat]
    refine ⟨mul_ne_zero two_ne_zero ((map_ne_zero φ).mpr hb),fun hx hφ _ => ?_⟩
    have he := ComplexEmbedding.isReal_iff.mpr hφ
    have hb' : 0 < (φ b).re := hp he.embedding (by
      rwa [← Real.norm_eq_abs, ← norm_real, he.coe_embedding_apply])
    simp [two_mul,hb']
  · intro φ t _
    obtain ⟨u,hu⟩ := exists_complex_aut_of_embedding φ
    rw [eval₂_C,map_mul,map_ofNat,norm_mul,Complex.norm_ofNat,← hu,← hz,map_pow,norm_pow]
    norm_num
    exact pow_le_pow_left₀ (norm_nonneg _) (hout u) _
  · intro _
    rw [eval₂_C,map_mul,map_ofNat,hz]
    norm_num

private theorem corrected_packet {b : K} {z : ℂ} (hr : 2 ≤ r) (hb : b ≠ 0)
    (hz : z^2 = algebraMap K ℂ b) (hi : IsIntegral ℤ z)
    (hout : ∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r:ℝ)*T)
    (hs : EvenAtSmall x (fun σ => σ z / z)) :
    ∃ e : Fin 2, ∃ p : Packet x r T, ∀ σ : Gal(ℂ/K),
      σ z / z = eps σ.toRingEquiv ^ e.val * phaseOf p.root σ.toRingEquiv := by
  by_cases h : ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v b
  · obtain ⟨p,hp⟩ := quadratic_packet hr hb hz hi hout h
    exact ⟨0,p,fun σ => by rw [Fin.val_zero,pow_zero,one_mul,hp]⟩
  push Not at h
  obtain ⟨w, hw, hbw⟩ := h
  obtain ⟨τ,hτ⟩ := exists_realAction w
  have hpos (v : K →+* ℝ) (hv : |v x| ≤ 1) : 0 < v (-b) := by
    obtain ⟨σ,hσ⟩ := exists_realAction v
    rw [map_neg,neg_pos]
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) ((map_ne_zero v).mpr hb)
    exact (not_lt.mpr hbw) ((hτ.sqrt_sign hb hz).mp
      ((hs v w hv hw σ τ hσ hτ).symm.trans ((hσ.sqrt_sign hb hz).mpr h)))
  have he : (I*z)^2 = algebraMap K ℂ (-b) := by rw [mul_pow,I_sq,hz,neg_one_mul,map_neg]
  have hI : IsIntegral ℤ I := IsIntegral.of_pow (show 0 < 4 by decide)
    (by rw [I_pow_four]; exact isIntegral_one)
  have ho (σ : RingAut ℂ) : ‖σ (I*z)‖ ≤ (r:ℝ)*T := by
    rw [map_mul,map_I σ,norm_mul,norm_mul,norm_I,norm_eps,one_mul,one_mul]
    exact hout _
  obtain ⟨p,hp⟩ := quadratic_packet hr (neg_ne_zero.mpr hb) he (hI.mul hi) ho hpos
  refine ⟨1,p,fun σ => ?_⟩
  rw [hp,Fin.val_one,pow_one,map_mul,mul_div_mul_comm]
  change _ = eps σ.toRingEquiv * (eps σ.toRingEquiv * _)
  rw [← mul_assoc,← sq,eps_sq,one_mul]

theorem packets_of_raw (hr : 2 ≤ r) (hT : 0 < T) (h : RawSupply K r T χ)
    (hc : EvenAtSmall x χ) : Packets x r T χ := by
  obtain ⟨n,hn,s,b,z,hb,hz,hi,ho,he⟩ := h
  have hs {v : K →+* ℝ} {σ : Gal(ℂ/K)} (hσ : realAction K v σ) : χ σ = σ z / z := by
    rw [he,prod_eq_one (fun i _ => (s i).real_phase hσ),mul_one]
  obtain ⟨e,p,hp⟩ := corrected_packet (x := x) hr hb hz hi ho
    (fun v w hv hw σ τ hσ hτ => (hs hσ).symm.trans ((hc v w hv hw σ τ hσ hτ).trans (hs hτ)))
  choose v hv using fun i => packet_of_seed hT (s i) x
  refine ⟨e, Fintype.card (Fin n) + 1, by simpa using hn, Transfer.prepend p v, fun σ => ?_⟩
  rw [he,hp,mul_assoc]
  have hprod := Transfer.prod_prepend p v (fun z => phaseOf z.root σ.toRingEquiv)
  rw [hprod]
  exact congrArg (fun t => eps σ.toRingEquiv ^ e.val * (phaseOf p.root σ.toRingEquiv * t))
    (prod_congr rfl fun i _ => (hv i σ.toRingEquiv).symm)

/-- The single level J works for every packet with this order and height bound. -/
theorem packet_letter (A : Data x) (hx : ‖algebraMap K ℂ x‖ < 1)
    (hT : 0 < T) (hf : Fits A r T J) (p : Packet x r T) :
    ∃ b : Letter J, ∀ σ : Gal(ℂ/K),
      phaseOf p.root σ.toRingEquiv = b.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ b.2.val := by
  obtain ⟨a,ha,ha'⟩ := A.exists_clears_le
  obtain ⟨V,hV⟩ := rounded_of_one_coordinate A p hT hf ha.1 ha' (one_coordinate A p.m J)
  obtain ⟨y,hy⟩ := coords_of_rounded A p ha.1 hV
  refine letter_of_coords p hx hf hy fun i => ?_
  refine short_coordinate A hf.dim (lagMass_le A) ha _ (hy.1 i) (i.val = 0) ?_
  intro φ
  by_cases hi : i.val = 0 <;> simpa [hi] using hy.2.2 i φ

theorem occurs_of_raw (A : Data x) (hx : ‖algebraMap K ℂ x‖ < 1) (hr : 2 ≤ r)
    (hT : 0 < T) (hf : Fits A r T J) (h : RawSupply K r T χ) (hc : EvenAtSmall x χ) :
    Occurs x J χ := by
  obtain ⟨e,n,hn,p,he⟩ := packets_of_raw hr hT h hc
  choose a ha using fun i => packet_letter A hx hT hf (p i)
  have hnJ := hn.trans hf.order
  let extend : Fin J → Letter J := fun i =>
    if hi : i.val < n then a ⟨i.val,hi⟩ else ⟨zeroBlock (hr.trans hf.order),0⟩
  refine ⟨(e,extend),fun σ => ?_⟩
  rw [he,mode]
  congr 1
  let value := fun a : Letter J => a.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ a.2.val
  refine Fintype.prod_of_injective (Fin.castLE hnJ) (Fin.castLE_injective hnJ) _ _ ?_ ?_
  · intro j hj
    have hj' : ¬ j.val < n := fun h0 => hj ⟨⟨j.val,h0⟩,rfl⟩
    change value (extend j) = 1
    rw [show extend j = ⟨zeroBlock (hr.trans hf.order),0⟩ from dite_eq_right hj']
    simp [value]
  · intro i
    change _ = value (extend (Fin.castLE hnJ i))
    rw [show extend (Fin.castLE hnJ i) = a i from dite_eq_left i.isLt]
    exact ha i σ

end TorsionFields.Budget
