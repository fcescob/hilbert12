import Research.Geometry.ReturnTower
import Research.Geometry.RayCharacter

/-! Simultaneous ray comparison on a finite part of an inverse tower. The
exceptional set is fixed before the precision or the inverse points are chosen. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge AlgebraicGeometry IntermediateField NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma support_lcm_subset {m a b : Modulus K}
    (ha : (finiteExponents a).support ⊆ (finiteExponents m).support)
    (hb : (finiteExponents b).support ⊆ (finiteExponents m).support) :
    (finiteExponents (a.lcm b)).support ⊆ (finiteExponents m).support := by
  intro v hv
  have h : a.finite*b.finite ≤ v.asIdeal := (le_inf Ideal.mul_le_left Ideal.mul_le_right).trans
    (Ideal.dvd_iff_le.mp ((mem_finiteExponents_support _ _).mp hv))
  rcases v.isPrime.mul_le.mp h with h | h
  · exact ha ((mem_finiteExponents_support _ _).mpr (Ideal.dvd_iff_le.mpr h))
  · exact hb ((mem_finiteExponents_support _ _).mpr (Ideal.dvd_iff_le.mpr h))

lemma primeTo_antitone_support {m n : Modulus K}
    (h : (finiteExponents n).support ⊆ (finiteExponents m).support) : PrimeTo m ≤ PrimeTo n := by
  intro a ha
  exact ⟨ha.1,(integral_coprime_iff_counts_zero n a ha.1).mpr fun v hv =>
    (integral_coprime_iff_counts_zero m a ha.1).mp ha.2 v (h hv)⟩

namespace Model
variable [Algebra K ℂ] (Y : Model K) [IsProper Y.π] {P : Y.Pt ℂ} {v : Place K} {m : Modulus K}

lemma finite_tower_conductor (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m)
    (hs : m.realPlaces = Finset.univ) (t : Finset (Y.Pt ℂ)) (ht : ↑t ⊆ Y.tower P v) :
    ∃ n : Modulus K, m.Divides n ∧ (finiteExponents n).support ⊆ (finiteExponents m).support ∧
      ∀ Q ∈ t, Y.pointField Q ≤ ray n := by
  induction t using Finset.induction_on with
  | empty => exact ⟨m,m.divides_reflexive,Finset.Subset.refl _,by simp⟩
  | @insert Q t _ ih =>
    have hQ := ht (Finset.mem_insert_self Q t)
    obtain ⟨a,ha,ha',h⟩ := ih (fun _ hx => ht (Finset.mem_insert_of_mem hx))
    obtain ⟨b,hb,_,h'⟩ := Y.conductor_in_support (Y.finiteOrbit_of_tower ho hQ) (hu _ hQ) hs
    have hl := a.divides_lcm_left b
    have hr := a.divides_lcm_right b
    refine ⟨a.lcm b,⟨hl.1.trans ha.1,ha.2.trans hl.2⟩,support_lcm_subset ha' hb,?_⟩
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact h'.trans ((cft K).rayField_mono_verified hr)
    · exact (h _ hR).trans ((cft K).rayField_mono_verified hl)

/-- Congruent principal ratios make the *actual* operators agree on each
specified inverse point, with no change to the set of exceptional primes. -/
theorem agree_on_finite_tower (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m)
    (hs : m.realPlaces = Finset.univ) (t : Finset (Y.Pt ℂ)) (ht : ↑t ⊆ Y.tower P v) :
    ∃ n : Modulus K, (finiteExponents n).support ⊆ (finiteExponents m).support ∧
      n.realPlaces ⊆ m.realPlaces ∧ ∀ a b : PrimeTo m, ∀ α : Kˣ,
      PrincipalRatio (awayId a) (awayId b) α → RayCongruentOne n α.val →
      ∀ Q ∈ t, Y.act (awayId a) Q = Y.act (awayId b) Q := by
  obtain ⟨n,hm,hn,h⟩ := Y.finite_tower_conductor ho hu hs t ht
  refine ⟨n,hn,hs ▸ Finset.subset_univ _,fun a b α hab hα Q hQ => ?_⟩
  let A : PrimeTo n := ⟨a.val, primeTo_antitone_support hn a.property⟩
  let B : PrimeTo n := ⟨b.val, primeTo_antitone_support hn b.property⟩
  have he : idealClass n A = idealClass n B := (DivisionPoints.RayGroup.idealClass_eq_iff A B).mpr
    ⟨α.val,hα,(principalRatio_iff _ _ _).mp hab⟩
  have hf := Y.finiteOrbit_of_tower ho (ht hQ)
  have hd := Y.defined_of_finiteOrbit hf
  have := (Y.defined_iff _).mp hd
  have := Y.finiteOrbit_abelian _ hd hf
  obtain ⟨R,hR⟩ := Y.descends_pointField Q
  have hret (w : Place K) (hw : ¬ n.finite ≤ w.asIdeal) : Y.Returns R w := by
    apply (Y.returns_change (Y.pointField Q).val R w).mp
    rw [hR]
    exact hu _ (ht hQ) w fun h => hw (hm.1.trans h)
  have hact : Y.act (awayId A) R = Y.act (awayId B) R := by
    rw [Y.act_away _ (h _ hQ) _ hret,Y.act_away _ (h _ hQ) _ hret,he]
  rw [← hR,← Y.change_act,← Y.change_act]
  exact congrArg (Y.change (Y.pointField Q).val) hact

variable {D : Type} [Field D] {χ : IdealCharacter K D}

/-- A neighborhood of the identity tested by an agreement on finitely many
inverse points contains a ray, using only the original ramification support. -/
theorem raySmall_of_finite_tower (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m)
    (hs : m.realPlaces = Finset.univ) (hχ : χ.Covers m) (W : Set Dˣ)
    (htest : ∃ t : Finset (Y.Pt ℂ), ↑t ⊆ Y.tower P v ∧ ∀ a b : PrimeTo m,
      idealClass m a = 1 → idealClass m b = 1 →
      (∀ Q ∈ t, Y.act (awayId a) Q = Y.act (awayId b) Q) →
      χ.value (awayId a) / χ.value (awayId b) ∈ W) :
    ConductorPower.RaySmall m (fun α => hχ.onRay α ∈ W) := by
  obtain ⟨t,ht,h⟩ := htest
  obtain ⟨n,hn,hs',he⟩ := Y.agree_on_finite_tower ho hu hs t ht
  refine ⟨n,hn,hs',fun α hα => ?_⟩
  obtain ⟨a,b,hab,ha,hb⟩ := exists_principalRatio_of_ray (mem_principalRayUnits.mp α.property)
  rw [hχ.onRay_apply α (hχ _ ha) (hχ _ hb) hab]
  exact h a b ha hb (he a b _ hab hα)

#print axioms agree_on_finite_tower
#print axioms raySmall_of_finite_tower
end Model
end TorsionFields.Geometry
