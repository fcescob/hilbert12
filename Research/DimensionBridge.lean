import Research.InverseSpectrum
import Mathlib.RingTheory.Spectrum.Prime.LTSeries

namespace TorsionFields.Rigidity.InverseSpectrum

open PrimeSpectrum

variable {R : Type*} [CommRing R]

private theorem dimension_eq_coheight (P : PrimeSpectrum R) :
    ringKrullDim (R ⧸ P.asIdeal) = ↑(Order.coheight P) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  rfl

variable [IsNoetherianRing R] [IsLocalRing R]

theorem exists_quotient_dim (P : PrimeSpectrum R) :
    ∃ d : ℕ, ringKrullDim (R ⧸ P.asIdeal) = ↑d := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Order.coheight_lt_top P).ne
  exact ⟨d, by rw [dimension_eq_coheight, ← hd, WithBot.coe_natCast]⟩

/-- Move a longest chain above `P` so that its first step contains `π`. -/
theorem degreeStep {P : PrimeSpectrum R} {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (hnot : π ∉ P.asIdeal) :
    ∃ T : PrimeSpectrum R, P ⋖ T ∧ π ∈ T.asIdeal ∧ ∃ d : ℕ,
      ringKrullDim (R ⧸ T.asIdeal) = ↑d ∧ ringKrullDim (R ⧸ P.asIdeal) = ↑(d + 1) := by
  have hmem (M : PrimeSpectrum R) (h : Order.coheight M = 0) : π ∈ M.asIdeal := by
    rwa [IsLocalRing.eq_maximalIdeal (PrimeSpectrum.isMax_iff.mp (Order.coheight_eq_zero.mp h))]
  obtain ⟨_ | d, hd⟩ := exists_quotient_dim P
  · rw [dimension_eq_coheight] at hd
    exact (hnot (hmem P (WithBot.coe_injective hd))).elim
  have hP : Order.coheight P = ↑(d + 1) := by
    rw [dimension_eq_coheight] at hd
    exact WithBot.coe_injective hd
  obtain ⟨p, hp, hl⟩ := Order.exists_series_of_coheight_eq_coe P hP
  have hlast : Order.coheight p.last = 0 := by
    simpa [RelSeries.last] using Order.coheight_eq_index_of_length_eq_head_coheight
      (p := p) (by rw [hp, hl, hP]) (Fin.last p.length)
  obtain ⟨q, hqπ, hlen, hhead, _⟩ := exist_ltSeries_mem_one_of_mem_last p (hmem _ hlast)
  have hq : q.head = P := hhead.symm.trans hp
  have hlength : q.length = d + 1 := hlen.symm.trans hl
  have hT : Order.coheight (q 1) = ↑d := by
    have h1 : 1 < q.length + 1 := by omega
    simpa [Fin.val_rev, Fin.one_eq_mk_of_lt h1, hlength] using
      Order.coheight_eq_index_of_length_eq_head_coheight (p := q) (by rw [hq, hlength, hP]) 1
  refine ⟨q 1, ⟨?_, ?_⟩, hqπ, d, ?_, hd⟩
  · exact lt_of_le_not_ge (hq.ge.trans (q.monotone (Fin.zero_le _))) fun h ↦ hnot (h hqπ)
  · intro U hPU hUT
    have hu := (Order.coheight_eq_coe_add_one_iff.mp (by simpa using hP :
      Order.coheight P = (d : ℕ∞) + 1)).2.2 U hPU
    exact (Order.coheight_strictAnti hUT (Order.coheight_lt_top _)).not_ge (hu.trans_eq hT.symm)
  · rw [dimension_eq_coheight, hT, WithBot.coe_natCast]

end TorsionFields.Rigidity.InverseSpectrum
