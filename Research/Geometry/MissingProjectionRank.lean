import Research.Geometry.MissingBase

noncomputable section
namespace TorsionFields.Geometry.Missing

open Module Multiplicative

variable {t s n : ℕ} [Fact t.Prime]

private theorem project_vectors {K ι : Type} [Field K] [Finite ι] (v : ι → Fin s → K)
    (h : Nat.card ι + n ≤ s) :
    ∃ p : (Fin s → K) →ₗ[K] (Fin n → K), Function.Surjective p ∧ ∀ i, p (v i) = 0 := by
  let P := Submodule.span K (Set.range v)
  have hP : finrank K P ≤ Nat.card ι := by
    let := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card]
    exact finrank_range_le_card v
  have hn : n ≤ finrank K ((Fin s → K) ⧸ P) := by
    have hd := P.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin] at hd
    omega
  let e := (finBasis K ((Fin s → K) ⧸ P)).equivFun
  let r := LinearMap.funLeft K K (Fin.castLE hn)
  refine ⟨r.comp (e.toLinearMap.comp P.mkQ), ?_, fun i => ?_⟩
  · exact (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castLE_injective hn)).comp
      (e.surjective.comp P.mkQ_surjective)
  · have hz : P.mkQ (v i) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (Set.mem_range_self _))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero, map_zero]

/-- Kill a subgroup of bounded size without losing more than that many
coordinates. The quotient is taken by the linear span of the given relations. -/
theorem project_away (A : Subgroup (V t s)) (h : Nat.card A + n ≤ s) :
    ∃ q : V t s →* V t n, Function.Surjective q ∧ A ≤ q.ker := by
  let src := (MulEquiv.piMultiplicative fun _ : Fin s => ZMod t).symm
  let tgt := MulEquiv.piMultiplicative fun _ : Fin n => ZMod t
  let v : A → Fin s → ZMod t := fun a => (src a.val).toAdd
  obtain ⟨p, hp, hz⟩ := project_vectors v h
  let f := AddMonoidHom.toMultiplicative p.toAddMonoidHom
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hp y.toAdd
    exact ⟨ofAdd x, congrArg ofAdd hx⟩
  refine ⟨tgt.toMonoidHom.comp (f.comp src.toMonoidHom),
    tgt.surjective.comp (hf.comp src.surjective), ?_⟩
  intro x hx
  change tgt (ofAdd (p (v ⟨x, hx⟩))) = 1
  rw [hz, ofAdd_zero, map_one]

#print axioms project_away
end TorsionFields.Geometry.Missing
