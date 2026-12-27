import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! A completion at a finitely generated ideal is a quotient of a finite-variable
power series ring over the original ring. -/
namespace TorsionFields.Geometry.Disk
open AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma exists_surjective_completion (I : Ideal R) (hI : I.FG)
    (f : R →+* S) (hf : Function.Surjective f) (J : Ideal S) (hJ : I.map f = J) :
    ∃ g : AdicCompletion I R →+* AdicCompletion J S, Function.Surjective g := by
  have hpow (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hJ]
  let F (n : ℕ) := (Ideal.quotientMap (J ^ n) f (hpow n)).comp (evalₐ I n).toRingHom
  have hF {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (F n) = F m := by
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := mk_surjective I R y
    simp only [F, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      evalₐ_mk, Ideal.quotientMap_mk]
    change Ideal.Quotient.mk (J ^ m) (f (x.val n)) = Ideal.Quotient.mk (J ^ m) (f (x.val m))
    apply Eq.symm
    rw [Ideal.Quotient.eq, ← map_sub]
    apply hpow m
    simpa only [smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp (x.property hmn)
  let g := liftRingHom J F hF
  have hg (x : R) : g (algebraMap R (AdicCompletion I R) x) =
      algebraMap S (AdicCompletion J S) (f x) := by
    apply ext_evalₐ
    intro n
    change evalₐ J n (liftRingHom J F hF (of I R x)) = evalₐ J n (of J S (f x))
    rw [evalₐ_liftRingHom, evalₐ_of]
    change Ideal.quotientMap (J ^ n) f (hpow n) (evalₐ I n (of I R x)) = _
    rw [evalₐ_of, Ideal.quotientMap_mk]
  have heq : (I.map (algebraMap R (AdicCompletion I R))).map g =
      J.map (algebraMap S (AdicCompletion J S)) := by
    have hcomp : g.comp (algebraMap R (AdicCompletion I R)) =
        (algebraMap S (AdicCompletion J S)).comp f := RingHom.ext hg
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hJ]
  have fg : J.FG := hJ ▸ hI.map f
  have := isAdicComplete_self I hI
  have : IsAdicComplete ((I.map (algebraMap R (AdicCompletion I R))).map g)
      (AdicCompletion J S) := heq.symm ▸ isAdicComplete_self J fg
  refine ⟨g, surjective_of_mk_map_comp_surjective
    (I := I.map (algebraMap R (AdicCompletion I R))) g ?_⟩
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalOneₐ J y)
  obtain ⟨r, rfl⟩ := hf s
  refine ⟨algebraMap R (AdicCompletion I R) r, ?_⟩
  rw [RingHom.comp_apply, hg, Ideal.Quotient.eq, heq, ← ker_evalOneₐ_eq_map J fg,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hs

/-- Noetherianity passes to completion, including completion of a singular stalk. -/
theorem isNoetherianRing_adicCompletion [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have hs : Function.Surjective (MvPolynomial.eval x) :=
    fun r => ⟨MvPolynomial.C r, MvPolynomial.eval_C _⟩
  have he : (MvPolynomial.idealOfVars (Fin n) R).map (MvPolynomial.eval x) = I := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    simpa only [Function.comp_def, MvPolynomial.eval_X] using hx
  obtain ⟨g, hg⟩ := exists_surjective_completion _ (MvPolynomial.idealOfVars_fg _ _) _ hs I he
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ g hg

#print axioms isNoetherianRing_adicCompletion
end TorsionFields.Geometry.Disk
