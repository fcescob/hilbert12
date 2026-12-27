import Research.Geometry.UnitSpectrumBase

/-! The character lattice of the connected unit torus and its Laurent coordinate ring. -/

noncomputable section
namespace TorsionFields.Geometry.UnitSpectrum

variable (K : Type) [Field K] [NumberField K]

/-- Pass to the class of each exponent modulo the integral row lattice. -/
def quotientMap : Laurent K →ₐ[ℂ] AddMonoidAlgebra ℂ (Weights K ⧸ rowLattice (allRows K)) :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (rowLattice (allRows K)).mkQ.toAddMonoidHom

theorem quotientMap_mon (n : Weights K) :
    quotientMap K (mon n) = AddMonoidAlgebra.single ((rowLattice (allRows K)).mkQ n) 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem exists_section :
    ∃ s : (Weights K ⧸ rowLattice (allRows K)) →ₗ[ℤ] Weights K,
      Function.LeftInverse (rowLattice (allRows K)).mkQ s := by
  have := rowLattice_allRows_quotient_free K
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (rowLattice (allRows K)).mkQ
    LinearMap.id (rowLattice (allRows K)).mkQ_surjective
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

theorem quotientMap_surjective : Function.Surjective (quotientMap K) := by
  obtain ⟨s, hs⟩ := exists_section K
  have he : (rowLattice (allRows K)).mkQ.toAddMonoidHom.comp s.toAddMonoidHom =
      AddMonoidHom.id _ := AddMonoidHom.ext hs
  have hid : (quotientMap K).comp (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ s.toAddMonoidHom) =
      AlgHom.id ℂ _ := by
    rw [quotientMap, ← AddMonoidAlgebra.mapDomainAlgHom_comp, he,
      AddMonoidAlgebra.mapDomainAlgHom_id]
  exact fun f => ⟨_, AlgHom.congr_fun hid f⟩

private lemma mon_sub_mon_mem {a b : Weights K} (h : a - b ∈ rowLattice (allRows K)) :
    mon a - mon b ∈ equations K := by
  have he : mon (a - b) * mon b = mon a := by
    change AddMonoidAlgebra.single (a - b) (1 : ℂ) * AddMonoidAlgebra.single b 1 =
      AddMonoidAlgebra.single a 1
    rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel, one_mul]
  have hm : mon (a - b) - 1 ∈ equations K := Ideal.subset_span ⟨_, h, rfl⟩
  simpa only [sub_mul, he, one_mul] using (equations K).mul_mem_right (mon b) hm

/-- Each pair of monomials with the same class agrees modulo the equations. Applying
this to a section of the quotient map proves that there are no other relations. -/
theorem equations_eq_ker : equations K = RingHom.ker (quotientMap K) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    have he : (rowLattice (allRows K)).mkQ n = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hn
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, quotientMap_mon, he,
      ← AddMonoidAlgebra.one_def, sub_self]
  · obtain ⟨s, hs⟩ := exists_section K
    let S := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ s.toAddMonoidHom
    let π := Ideal.Quotient.mkₐ ℂ (equations K)
    have he : π = (π.comp S).comp (quotientMap K) := by
      refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
      change π (mon n) = π (S (quotientMap K (mon n)))
      rw [quotientMap_mon, show S (AddMonoidAlgebra.single ((rowLattice (allRows K)).mkQ n) 1) =
        mon (s ((rowLattice (allRows K)).mkQ n)) from AddMonoidAlgebra.mapDomain_single]
      apply Ideal.Quotient.eq.mpr
      exact mon_sub_mon_mem K ((Submodule.Quotient.eq _).mp (hs _).symm)
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π f = 0
    rw [he, AlgHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]

/-- The coordinate algebra is the Laurent algebra of the quotient lattice. -/
def equationsEquiv : (Laurent K ⧸ equations K) ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ (Weights K ⧸ rowLattice (allRows K)) :=
  (Ideal.quotientEquivAlgOfEq ℂ (equations_eq_ker K)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (quotientMap_surjective K))

theorem equationsEquiv_mk (f : Laurent K) :
    equationsEquiv K (Ideal.Quotient.mk (equations K) f) = quotientMap K f := by
  rw [equationsEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The section embeds the exponent group into a product of copies of `ℤ`, so it
has unique sums and its group algebra is a domain. -/
theorem equations_prime : (equations K).IsPrime := by
  obtain ⟨s, hs⟩ := exists_section K
  have : UniqueSums (Weights K ⧸ rowLattice (allRows K)) :=
    UniqueSums.of_injective_addHom s.toAddHom hs.injective inferInstance
  rw [equations_eq_ker]
  exact RingHom.ker_isPrime _

#print axioms quotientMap_mon
#print axioms quotientMap_surjective
#print axioms equations_eq_ker
#print axioms equationsEquiv
#print axioms equationsEquiv_mk
#print axioms equations_prime

end TorsionFields.Geometry.UnitSpectrum
