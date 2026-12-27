import Research.Geometry.OpenIntegral
import Research.Geometry.TowerControl

/-! Return comparisons and ray action without properness. The integral
extensions at the places in question replace the existence part of the
valuative criterion. Separatedness still gives uniqueness. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IntermediateField Hilbert12 NyllBridge
open ReturnComparison VerticalBranch
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (Y : Model K)

/-- An integral lift of a returning point returns by valuative uniqueness. -/
theorem compares_of_integral_returns (P : Y.Pt L) (v : Place K) (hr : Y.Returns P v)
    (hu : ∀ w : Place L, w.asIdeal.LiesOver v.asIdeal → Y.IntegralAt P w) :
    Y.Compares P v := by
  obtain ⟨n, hn, hp⟩ := hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at hp
  intro w σ hσ
  obtain ⟨Z, hl, hπ⟩ := hu w hσ.1
  let D := w.valuationSubringAtPrime L
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) w.ne_bot D
  apply compare_at_integral Y P v w σ hσ (primeId v ^ n) D Z hl hπ
  let b := primeId v * primeId v ^ n
  let S : ValuativeCommSq Y.π := ⟨D, L, P.val, valuationBase w,
    ⟨P.property.trans (valuationBase_generic w).symm⟩⟩
  have hl' : sp (algebraMap D L) ≫ Z ≫ Y.ψ b = P.val := by
    rw [← Category.assoc, hl]
    exact congrArg Subtype.val hp
  have hπ' : (Z ≫ Y.ψ b) ≫ Y.π = valuationBase w := by rw [Category.assoc, Y.over, hπ]
  let l : S.commSq.LiftStruct := ⟨Z, hl, hπ⟩
  let l' : S.commSq.LiftStruct := ⟨Z ≫ Y.ψ b, hl', hπ'⟩
  have : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion Y.π S
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim l' l)

variable [Algebra K ℂ] {P : Y.Pt ℂ} [NumberField (Y.pointField P)]

/-- Integral return at all prolongations removes a prime from the conductor. -/
theorem conductor_avoids_integral_return (hd : Y.Defined P) (ho : Y.FiniteOrbit P)
    {f : Modulus K} (hf : (cft K).IsConductor (Y.pointField P) f)
    (Q : Y.Pt (Y.pointField P)) (hQ : Y.change (Y.pointField P).val Q = P)
    {v : Place K} (hr : Y.Returns Q v)
    (hu : ∀ w : Place (Y.pointField P), w.asIdeal.LiesOver v.asIdeal → Y.IntegralAt Q w) :
    ¬ f.finite ≤ v.asIdeal :=
  Y.conductor_avoids_compares hd ho hf Q hQ (Y.compares_of_integral_returns Q v hr hu)

/-- Agreement on one point, with no enlargement of the exceptional support.
The lcm ensures that every prime used to evaluate the Artin action is one
where both return and integrality are known. -/
theorem agree_on_integral_point (hd : Y.Defined P) (ho : Y.FiniteOrbit P)
    (Q : Y.Pt (Y.pointField P)) (hQ : Y.change (Y.pointField P).val Q = P)
    {m : Modulus K} (hs : m.realPlaces = Finset.univ)
    (hr : ∀ v : Place K, ¬ m.finite ≤ v.asIdeal → Y.Returns Q v)
    (hu : ∀ v : Place K, ¬ m.finite ≤ v.asIdeal →
      ∀ w : Place (Y.pointField P), w.asIdeal.LiesOver v.asIdeal → Y.IntegralAt Q w) :
    ∃ n : Modulus K, (finiteExponents n).support ⊆ (finiteExponents m).support ∧
      n.realPlaces ⊆ m.realPlaces ∧ ∀ a b : PrimeTo m, ∀ α : Kˣ,
      PrincipalRatio (awayId a) (awayId b) α → RayCongruentOne n α.val →
      Y.act (awayId a) P = Y.act (awayId b) P := by
  let E := Y.pointField P
  have hE : FiniteDimensional K E := (Y.defined_iff _).mp hd
  have hA : IsAbelianGalois K E := Y.finiteOrbit_abelian P hd ho
  have hf : IsFiniteAbelian K E := ⟨hE, hA.toIsGalois, fun _ _ => mul_comm' _ _⟩
  obtain ⟨f, hcond, _⟩ := (cft K).existsUnique_signedConductor E hf
  have hcmp (v : Place K) (hv : ¬ m.finite ≤ v.asIdeal) : Y.Compares Q v :=
    Y.compares_of_integral_returns Q v (hr v hv) (hu v hv)
  have hfm : (finiteExponents f).support ⊆ (finiteExponents m).support := by
    intro v hv
    rw [mem_finiteExponents_support, Ideal.dvd_iff_le] at hv ⊢
    exact by_contra fun hm => Y.conductor_avoids_compares hd ho hcond Q hQ (hcmp v hm) hv
  let n := m.lcm f
  have hn : (finiteExponents n).support ⊆ (finiteExponents m).support :=
    support_lcm_subset (Finset.Subset.refl _) hfm
  have hle : E ≤ ray n := (hcond n).mpr (m.divides_lcm_right f)
  have hc (v : Place K) (hv : ¬ n.finite ≤ v.asIdeal) : Y.Compares Q v :=
    hcmp v fun h => hv ((m.divides_lcm_left f).1.trans h)
  refine ⟨n, hn, hs ▸ Finset.subset_univ _, fun a b α hab hα => ?_⟩
  let A : PrimeTo n := ⟨a.val, primeTo_antitone_support hn a.property⟩
  let B : PrimeTo n := ⟨b.val, primeTo_antitone_support hn b.property⟩
  have he : idealClass n A = idealClass n B := (DivisionPoints.RayGroup.idealClass_eq_iff A B).mpr
    ⟨α.val, hα, (principalRatio_iff _ _ _).mp hab⟩
  have hact : Y.act (awayId A) Q = Y.act (awayId B) Q := by
    rw [Y.act_away_of_compares E hle Q hc, Y.act_away_of_compares E hle Q hc, he]
  rw [← hQ, ← Y.change_act, ← Y.change_act]
  exact congrArg (Y.change E.val) hact

#print axioms compares_of_integral_returns
#print axioms conductor_avoids_integral_return
#print axioms act_away_of_compares
#print axioms agree_on_integral_point
end TorsionFields.Geometry.Model
