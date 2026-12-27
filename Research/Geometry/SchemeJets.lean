import Research.Geometry.InverseEvaluationMoving
import Research.Geometry.DiskTransfer
import Research.Geometry.StalkFinite

/-! Return maps on an integral model at a possibly bad prime. Pointwise
agreement is only needed on the geometric inverse points, not on their
thickenings. The resulting convergence is on all characteristic-zero jets. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {O : Type} [CommRing O] [IsLocalRing O] [IsDomain O]
  {X : Scheme.{0}} {π : X ⟶ Spec (CommRingCat.of O)} {p : O} {Q : ℕ}
  {f : X ⟶ X} {z : Spec (CommRingCat.of O) ⟶ X} {y : X}

omit [IsDomain O] in
lemma finite_stalk_residue [Finite (ResidueField O)] (hy : z (closedPoint O) = y) :
    Finite (ResidueField (X.presheaf.stalk y)) :=
  Finite.of_injective _ (ResidueField.map (sectionEval z y hy)).injective

variable [IsPrecomplete (maximalIdeal O) O] [Finite (ResidueField O)]

/-- The density and jet conclusion for a proper return on a local model. Only
the completion at the generic section, not the whole special disk, is required
to be a domain. -/
theorem Reduces.inverse_jets [IsLocallyNoetherian X] [IsReduced X] [IsFinite f] [IsDominant f]
    (hr : Reduces π f p Q) (hp : p ∈ maximalIdeal O) (hp0 : p ≠ 0) (hQ : 1 < Q)
    (hz : z ≫ π = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y) (hf : f y = y)
    (he : EtaleAt (loop f y hf) (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal)))
    {ι : Type*} {l : Filter ι} {U : ι → (X ⟶ X)} (hU : ∀ i, U i y = y)
    (hfix : ∀ P ∈ inverseOrbit (loop f y hf) (sectionPrime z y hy),
      ∀ᶠ i in l, ∀ b, loop (U i) y (hU i) b - b ∈ P.asIdeal) :
    JetsTendstoId (sectionPrime z y hy) l (fun i => loop (U i) y (hU i)) := by
  let R := X.presheaf.stalk y
  let : Algebra O R := (stalkBase π y).toAlgebra
  have hy' : π y = closedPoint O := by
    rw [← hy]
    exact congrArg (fun g : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O) =>
      g (closedPoint O)) hz
  have := stalkBase_isLocalHom hy'
  have hs : p ∈ (π y).asIdeal := by rw [hy']; exact hp
  have hpre := hr.preimage_singleton hs
  have := finite_stalk_residue hy
  have := sectionPrime_finite (π := π) (y := y) rfl hz hy
  exact frobenius_inverse_jets_of_completion O (loop_finite f y hf hpre)
    (loop_injective f y hf hpre) (loop_stalkBase hr.over hf) (π := p)
    (map_maximalIdeal_le (stalkBase π y) (Ideal.mem_map_of_mem _ hp)) hQ
    (hr.loop_congr hf) (notMem_sectionPrime hz hy hp0) (sectionPrime_fixed hzf hy hf) he hd
    (fun P hP a => (hfix P hP).mono fun _ h => h a)

variable {K : Type} [Field K] [NumberField K] {Y : Model K} [IsProper Y.π]
  {g : Spec (CommRingCat.of O) ⟶ Base K} {j : X ⟶ pullback Y.π g} [IsClosedImmersion j]
  {v : Place K} {r : ℕ}

omit [IsPrecomplete (maximalIdeal O) O] [Finite (ResidueField O)] [IsDomain O] in
lemma isFinite_prime_return (hv : g (closedPoint O) = ⟨v.asIdeal,inferInstance⟩)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r)) : IsFinite f := by
  have hi (n : ℕ) : IsFinite (Y.baseEnd g (primeId v ^ n)) := by
    induction n with
    | zero => rw [pow_zero,Y.baseEnd_one]; infer_instance
    | succ n ih =>
      have := Y.isFinite_baseEnd_of_specializes v g (fun x => hv ▸
        (specializes_closedPoint x).map g.continuous)
      rw [pow_succ,Y.baseEnd_mul]
      infer_instance
  have := hi r
  apply (IsFinite.comp_iff (g := j)).mp
  rw [hf]
  infer_instance

variable [Algebra K ℂ] {u : IdeleGroup K} {U : Level K → (X ⟶ X)}

/-- Arithmetic inverse rigidity on a closed component of a local base change.
The idèle fixes the global field, not a separately postulated family of local
inverse points. The ambient model can have singular and nonreduced fibers. -/
theorem jets_of_fixing_finiteField [IsNoetherianRing O] [IsReduced X] [IsDominant f]
    (F : Type) [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
    (hg : sp (algebraMap O F) ≫ g = genericMap K F)
    (hv : g (closedPoint O) = ⟨v.asIdeal,inferInstance⟩)
    (hp : maximalIdeal O = Ideal.span {p}) (hp0 : p ≠ 0) {e : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) (hdiv : e ∣ r) (hr : 0 < r)
    (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
    (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
    (hfy : f y = y) (hUy : ∀ m, U m y = y)
    (he : EtaleAt (loop f y hfy) (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal))) :
    JetsTendstoId (sectionPrime z y hy) atTop (fun m => loop (U m) y (hUy m)) := by
  have := isFinite_prime_return hv hf
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ pullback.snd Y.π g)
  have hred := (baseEnd_reduces_of_closedPoint Y v g hv hp hcard hdiv).restrict j f hf
  have hp' : p ∈ maximalIdeal O := hp.symm ▸ Ideal.subset_span (Set.mem_singleton p)
  have hq : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact hred.inverse_jets hp' hp0 (one_lt_pow₀ hq hr.ne') hz hzf hy hfy he hd hUy
    (eventually_loop_of_moving_prime F hg M hfix hr hf hU hz hzf hy hfy hUy)

#print axioms Reduces.inverse_jets
#print axioms jets_of_fixing_finiteField
end TorsionFields.Geometry.Disk
