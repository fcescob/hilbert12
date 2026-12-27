import Research.Geometry.ClosedContraction
import Research.Geometry.OpenIntegral
import Research.Geometry.PartialBoundary

/-! Uniform integrality on periodic families. The exceptional places are fixed
before the extension field, the prolongation, and the family of points. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter ReturnComparison

variable {K : Type} [Field K] [NumberField K] (Y : Model K) (S : Submonoid (Id K))

/-- A returning point in `U` has some translate whose reduction lies in `U`.
Otherwise the reduction lies in the horizontal closed boundary, and contraction
would put the original point in the complement of `U`. -/
theorem eventually_exists_act_reduction_mem (U : Y.X.Opens) :
    ∀ᶠ v : Place K in cofinite, ∀ m : ℕ, 0 < m → primeId v ^ m ∈ S →
      ∀ {D : Type} [Field D] [NumberField D] [Algebra K D] (P : Y.Pt D),
        Y.Returns P v → Y.tangentPoint P ∈ U → ∀ w : Place D, w.asIdeal.LiesOver v.asIdeal →
        ∀ Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X,
          sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = P.val →
          Z ≫ Y.π = VerticalBranch.valuationBase w →
          ∃ b ∈ S, Y.ψ b (Z (closedPoint (w.valuationSubringAtPrime D))) ∈ U := by
  obtain ⟨-, hWD, -, hZW, heq, X, i, hred, hi, hflat, hr, hequiv⟩ :=
    Y.exists_partialBoundary S _ U.isOpen.isClosed_compl
  filter_upwards [heq] with v hv m hm hmS
  obtain ⟨g, hg⟩ := hequiv _ hmS
  have hs : Set.MapsTo (Y.ψ (primeId v ^ m)) (Set.range i) (Set.range i) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, by rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]⟩
  intro D _ _ _ P hp hU w hw Z hZ hπ
  by_contra! h
  have hc : Y.π (Z (closedPoint (w.valuationSubringAtPrime D))) = ⟨v.asIdeal, inferInstance⟩ := by
    change (Z ≫ Y.π) (closedPoint (w.valuationSubringAtPrime D)) = _
    rw [hπ]
    exact VerticalBranch.valuationBase_center w hw
  have hz : Z (closedPoint (w.valuationSubringAtPrime D)) ∈ Set.range i :=
    hr.ge ((hv _ hc).mpr (Set.mem_iInter.mpr fun b : S ↦ h b.val b.property))
  have ht := Y.tangentPoint_mem_of_reduction P v w hw Z hZ hπ i hflat hm hs hp hz
  exact hWD (hZW (hr.le ht)) hU

/-- If lifting integrality works over `U`, it works uniformly for a periodic
family whenever the image point is *generically* in `U`. Only the exceptional
set of the horizontal boundary and the prime powers in `S` enter the bound. -/
theorem eventually_integralAt_of_act (a : Id K) (U : Y.X.Opens)
    (hS : ∀ᶠ v : Place K in cofinite, ∃ m : ℕ, 0 < m ∧ primeId v ^ m ∈ S) :
    ∀ᶠ v : Place K in cofinite, ∀ {D : Type} [Field D] [NumberField D] [Algebra K D]
      (T : Y.Pt D → Prop), (∀ P, T P → ∀ b ∈ S, T (Y.act b P)) →
      (∀ P, T P → ∀ b ∈ S, ∃ n : ℕ, 0 < n ∧ Y.act (b ^ n) P = P) →
      ∀ w : Place D, w.asIdeal.LiesOver v.asIdeal →
      (∀ P, T P → ∀ Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X,
        sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = (Y.act a P).val →
        Z ≫ Y.π = VerticalBranch.valuationBase w →
        Z (closedPoint (w.valuationSubringAtPrime D)) ∈ U → Y.IntegralAt P w) →
      ∀ P, T P → T (Y.act a P) → Y.tangentPoint (Y.act a P) ∈ U →
        Y.IntegralAt (Y.act a P) w → Y.IntegralAt P w := by
  filter_upwards [hS, Y.eventually_exists_act_reduction_mem S U] with v hpr hv
  obtain ⟨m, hm, hmS⟩ := hpr
  intro D _ _ _ T hstable hperiod w hw hlift P hP hQ hU hI
  obtain ⟨n, hn, hret⟩ := hperiod _ hQ _ hmS
  have hp : Y.Returns (Y.act a P) v :=
    ⟨m * n, Nat.mul_pos hm hn, by rw [pow_mul]; exact hret⟩
  obtain ⟨Z, hZ, hπ⟩ := hI
  obtain ⟨b, hb, hbU⟩ := hv m hm hmS _ hp hU w hw Z hZ hπ
  have hi := hlift _ (hstable _ hP b hb) (Z ≫ Y.ψ b) (by
    rw [← Category.assoc, hZ, Y.act_comm b a P]; rfl)
    (by rw [Category.assoc, Y.over, hπ]) hbU
  obtain ⟨k, hk, hback⟩ := hperiod P hP b hb
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ', Y.act_mul] at hback
  rw [← hback]
  exact hi.act (b ^ l)

#print axioms eventually_exists_act_reduction_mem
#print axioms eventually_integralAt_of_act
end TorsionFields.Geometry.Model
