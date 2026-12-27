import Research.Geometry.MissingBase

/-! Unit rank and integral directions in the common kernel of the rows. -/

noncomputable section
namespace TorsionFields.Geometry.Missing

open NumberField TorsionFields.Rigidity.CM
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

private lemma torsion_eq_top_iff : NumberField.Units.torsion K = ⊤ ↔ Finite (𝓞 K)ˣ := by
  rw [Subgroup.eq_top_iff']
  refine ⟨fun h => Finite.of_surjective (Subtype.val : NumberField.Units.torsion K → (𝓞 K)ˣ)
    (fun u => ⟨⟨u, h u⟩, rfl⟩), fun _ u => ?_⟩
  exact (CommGroup.mem_torsion u).mpr (isOfFinOrder_of_finite u)

/-- Dirichlet's rank vanishes exactly for a finite group of global units. -/
theorem units_rank_eq_zero_iff_finite : NumberField.Units.rank K = 0 ↔ Finite (𝓞 K)ˣ := by
  rw [← NumberField.Units.finrank_modTorsion, Module.finrank_eq_zero_iff_of_free,
    ← torsion_eq_top_iff]
  exact QuotientGroup.subsingleton_iff

theorem infinite_units_of_cm [IsCMField K] (hd : 2 < Module.finrank ℚ K) : Infinite (𝓞 K)ˣ := by
  rw [← not_finite_iff_infinite, ← units_rank_eq_zero_iff_finite, NumberField.Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
  rw [IsTotallyComplex.finrank] at hd
  omega

theorem rowLattice_allRows_eq_top [Finite (𝓞 K)ˣ] : rowLattice (allRows K) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun n =>
    (mem_rowLattice_allRows_iff_isOfFinOrder n).mpr fun u => ?_
  let f : (𝓞 K)ˣ →* ℂ :=
    { toFun := fun x => ∏ i : Emb K, i (x : K) ^ n i
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_zpow, Finset.prod_mul_distrib] }
  exact f.isOfFinOrder (isOfFinOrder_of_finite u)

/-- If every character lies in the lattice, the singleton weights force absolute value
one at every infinite place, so every global unit belongs to the finite torsion subgroup. -/
theorem rowLattice_allRows_eq_top_iff : rowLattice (allRows K) = ⊤ ↔ Finite (𝓞 K)ˣ := by
  refine ⟨fun h => (torsion_eq_top_iff K).mp ?_, fun _ => rowLattice_allRows_eq_top K⟩
  refine (Subgroup.eq_top_iff' _).mpr fun u => (NumberField.Units.mem_torsion K).mpr fun v => ?_
  let i := v.embedding.toRatAlgHom
  have he := (mem_rowLattice_allRows_iff_isOfFinOrder (indicator {i})).mp
    (Submodule.eq_top_iff'.mp h _) u
  simpa [indicator, pow_ite, i, InfinitePlace.norm_embedding_eq] using he.norm_eq_one

/-- A coordinate of a basis of the free quotient gives an integral functional taking
the value one. Hence its weights cannot all vanish modulo any prime. -/
theorem exists_direction_weights [Infinite (𝓞 K)ˣ] (t : ℕ) [Fact t.Prime] :
    ∃ w : Emb K → ℤ, (∀ B ∈ allRows K, ∑ i, indicator B i * w i = 0) ∧
      ∃ i, (w i : ZMod t) ≠ 0 := by
  let L := rowLattice (allRows K)
  have : Nontrivial ((Emb K → ℤ) ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr fun h =>
    ((rowLattice_allRows_eq_top_iff K).mp h).false
  have : Module.Free ℤ ((Emb K → ℤ) ⧸ L) := rowLattice_allRows_quotient_free K
  let b := Module.Free.chooseBasis ℤ ((Emb K → ℤ) ⧸ L)
  obtain ⟨j⟩ := b.index_nonempty
  let f := (b.coord j).comp L.mkQ
  let w (i : Emb K) := f (Pi.basisFun ℤ (Emb K) i)
  have eval (n : Emb K → ℤ) : ∑ i, n i * w i = f n := by
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using
      congrArg f ((Pi.basisFun ℤ (Emb K)).sum_repr n)
  refine ⟨w, fun B hB => ?_, ?_⟩
  · have he : L.mkQ (indicator B) = 0 :=
      (Submodule.Quotient.mk_eq_zero L).mpr (indicator_mem_rowLattice hB)
    rw [eval, show f = _ from rfl, LinearMap.comp_apply, he, map_zero]
  · obtain ⟨n, hn⟩ := L.mkQ_surjective (b j)
    have he : ∑ i, n i * w i = 1 := by
      rw [eval]
      simp [f, hn, Module.Basis.coord_apply]
    by_contra! hz
    have := congrArg (Int.cast : ℤ → ZMod t) he
    simp [hz] at this

#print axioms units_rank_eq_zero_iff_finite
#print axioms infinite_units_of_cm
#print axioms rowLattice_allRows_eq_top
#print axioms rowLattice_allRows_eq_top_iff
#print axioms exists_direction_weights

end TorsionFields.Geometry.Missing
