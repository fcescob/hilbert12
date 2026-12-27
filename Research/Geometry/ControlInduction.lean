import Research.Geometry.BlockTest
import Research.Geometry.StableClosure

/-! Control on one nonempty open of every surjective reduced closed subsystem
    implies uniform control on all complex points. -/
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Filter

/-- If every point of `C` has a predecessor in `C`, the same holds for the
    smaller closed set `C ∩ f ⁻¹' C`, whose image is exactly `C`. -/
theorem image_eq_of_subset_image {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {f : X → X} {C : Set X} (hf : Continuous f) (hc : IsClosed C) (h : C ⊆ f '' C) :
    f '' C = C := by
  suffices ∀ T : Closeds X, (T : Set X) ⊆ f '' T → f '' T = (T : Set X) from this ⟨C, hc⟩ h
  intro T
  have hw : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  induction T using hw.induction with
  | h T ih =>
    intro ht
    let D : Closeds X := ⟨(T : Set X) ∩ f ⁻¹' T, T.2.inter (T.2.preimage hf)⟩
    have he : f '' D = (T : Set X) :=
      (Set.image_inter_preimage f T T).trans (Set.inter_eq_right.mpr ht)
    have hd : D ≤ T := Set.inter_subset_left
    have e : D = T := by
      refine hd.eq_or_lt.resolve_right fun hl ↦ ?_
      have hi := ih D hl (by rw [he]; exact hd)
      exact hl.ne (Closeds.ext (hi.symm.trans he))
    rwa [e] at he

namespace Model
variable {K : Type} [Field K] [NumberField K]

section Points
variable {F : Type} [Field F] [Algebra K F] (Y : Model K)

lemma supportPoint_act (a : Id K) (P : Y.Pt F) :
    Y.supportPoint (Y.act a P) = Y.genericEnd a (Y.supportPoint P) := by
  have he : Y.genericPoint (Y.act a P) = Y.genericPoint P ≫ Y.genericEnd a := by
    apply pullback.hom_ext <;> simp [act]
  rw [supportPoint, he]
  rfl

lemma geometricEnd_surjective_of_genericEnd (F : Type) [Field F] [Algebra K F] (a : Id K)
    (ha : Function.Surjective (Y.genericEnd a)) : Function.Surjective (Y.geometricEnd F a) := by
  intro x
  have hx : Y.geometricToGeneric F x ∈ Set.range (Y.baseEnd (genericMap K K) a) := ha _
  change x ∈ Set.range (Y.baseEnd (genericMap K F) a)
  rw [Y.range_baseEnd] at hx ⊢
  change (Y.geometricToGeneric F ≫ pullback.fst Y.π (genericMap K K)) x ∈ Set.range (Y.ψ a) at hx
  rwa [Y.geometricToGeneric_fst] at hx

lemma act_surjective_of_genericEnd [IsProper Y.π] [IsAlgClosed F] (a : Id K)
    (ha : Function.Surjective (Y.genericEnd a)) : Function.Surjective (Y.act (F := F) a) := by
  intro P
  obtain ⟨x, hx⟩ := Y.geometricEnd_surjective_of_genericEnd F a ha (Y.geometricPoint P)
  obtain ⟨Q, _, hQ⟩ := Y.exists_act_of_geometricEnd a P hx
  exact ⟨Q, hQ⟩

variable {Y} (j : Y.ClosedSubsystem)

lemma ClosedSubsystem.supportPoint_push (P : j.model.Pt F) :
    Y.supportPoint (j.push P) = j.baseMap (genericMap K K) (j.model.supportPoint P) := by
  have he : Y.genericPoint (j.push P) = j.model.genericPoint P ≫ j.baseMap (genericMap K K) := by
    apply pullback.hom_ext <;> simp [ClosedSubsystem.push]
  rw [supportPoint, he]
  rfl

lemma ClosedSubsystem.mem_range_push_iff_supportPoint (P : Y.Pt F) :
    P ∈ Set.range j.push ↔ Y.supportPoint P ∈ Set.range (j.baseMap (genericMap K K)) := by
  rw [j.mem_range_push_iff P (IsLocalRing.closedPoint F), j.range_baseMap]
  change _ ↔ (Y.genericPoint P ≫ pullback.fst Y.π (genericMap K K)) (IsLocalRing.closedPoint F)
    ∈ Set.range j.ι
  rw [Y.genericPoint_fst]

end Points

variable [Algebra K ℂ] {Y Z : Model K} {S : Set (Row K)}

/-- An equivariant map along which finite orbits lift transports the same
    exponents and the same cofinite set of places. -/
lemma Controlled.image {W : Set (Y.Pt ℂ)} (h : Y.Controlled S W) (i : Y.Pt ℂ → Z.Pt ℂ)
    (hi : ∀ a P, i (Y.act a P) = Z.act a (i P))
    (hf : ∀ P, Z.FiniteOrbit (i P) → Y.FiniteOrbit P) : Z.Controlled S (i '' W) := by
  have transfer {ℓ : Place ℚ} {e : ℕ} (ht : ∀ P ∈ W, Y.FiniteOrbit P → Y.BlockTest S ℓ e P) :
      ∀ Q ∈ i '' W, Z.FiniteOrbit Q → Z.BlockTest S ℓ e Q := by
    rintro _ ⟨P, hP, rfl⟩ ho u hu M
    filter_upwards [ht P hP (hf P ho) u hu M] with n hn
    rw [← hi, hn]
  refine ⟨fun ℓ ↦ ?_, h.2.mono fun _ ht ↦ transfer ht⟩
  obtain ⟨e, he, ht⟩ := h.1 ℓ
  exact ⟨e, he, transfer ht⟩

lemma Controlled.push (j : Y.ClosedSubsystem) {W : Set (j.model.Pt ℂ)}
    (h : j.model.Controlled S W) : Y.Controlled S (j.push '' W) :=
  h.image j.push j.push_act fun P ↦ (j.finiteOrbit_push P).mp

lemma Controlled.act [IsProper Y.π] {W : Set (Y.Pt ℂ)} (h : Y.Controlled S W) (a : Id K) :
    Y.Controlled S (Y.act a '' W) :=
  h.image (Y.act a) (fun b P ↦ Y.act_comm b a P) fun P ↦ (Y.finiteOrbit_act_iff a P).mp

/-- A point outside the image of the excluded set lifts outside that set. -/
lemma Controlled.off_image [IsProper Y.π] {C : Set Y.genericFiber}
    (h : Y.Controlled S {P | Y.supportPoint P ∉ C}) (a : Id K)
    (ha : Function.Surjective (Y.genericEnd a)) :
    Y.Controlled S {P | Y.supportPoint P ∉ Y.genericEnd a '' C} := by
  refine (h.act a).mono ?_
  intro P hP
  obtain ⟨Q, rfl⟩ := Y.act_surjective_of_genericEnd a ha P
  exact ⟨Q, fun hQ ↦ hP ⟨_, hQ, (Y.supportPoint_act a Q).symm⟩, rfl⟩

variable (Y S)

/-- A minimal closed exceptional set is least since control is preserved by
    finite unions of the complementary loci. -/
theorem exists_least_control_exception :
    ∃ C : Set Y.genericFiber, IsClosed C ∧ Y.Controlled S {P | Y.supportPoint P ∉ C} ∧
      ∀ D : Set Y.genericFiber, IsClosed D → Y.Controlled S {P | Y.supportPoint P ∉ D} → C ⊆ D := by
  have : NoetherianSpace Y.genericFiber := Y.geometricFiber_noetherian K
  let A : Set (Closeds Y.genericFiber) := {C | Y.Controlled S {P | Y.supportPoint P ∉ C}}
  have hempty : Y.Controlled S ∅ :=
    ⟨fun _ ↦ ⟨1, Nat.one_pos, fun _ h ↦ False.elim h⟩,
      Eventually.of_forall fun _ _ h ↦ False.elim h⟩
  have htop : ⊤ ∈ A := hempty.mono fun _ h ↦ h trivial
  obtain ⟨C, hC, hmin⟩ := wellFounded_lt.has_min A ⟨⊤, htop⟩
  change Y.Controlled S {P | Y.supportPoint P ∉ C} at hC
  refine ⟨C, C.2, hC, fun D hd hD ↦ ?_⟩
  let T : Closeds Y.genericFiber := ⟨(C : Set Y.genericFiber) ∩ D, C.2.inter hd⟩
  have hT : T ∈ A := by
    refine (hC.union hD).mono ?_
    intro P hP
    exact or_iff_not_imp_left.mpr fun hn hp ↦ hP ⟨not_not.mp hn, hp⟩
  have ht : T ≤ C := Set.inter_subset_left
  have e := ht.eq_or_lt.resolve_right (hmin T hT)
  exact fun _ hx ↦ (show _ ∈ T from e.ge hx).2

/-- The least exceptional set, if nonempty, defines a genuine surjective
    reduced closed subsystem. A controlled relative open then shrinks it. -/
theorem controlled_of_closedSubsystem_open [IsProper Y.π]
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a))
    (hlocal : ∀ j : Y.ClosedSubsystem, AlgebraicGeometry.IsReduced j.model.X → IsProper j.model.π →
      (∀ a, Function.Surjective (j.model.geometricEnd K a)) → Nonempty j.model.genericFiber →
      ∃ V : j.model.genericFiber.Opens, Nonempty V ∧
        j.model.Controlled S {P | j.model.supportPoint P ∈ V}) :
    Y.Controlled S Set.univ := by
  have : NoetherianSpace Y.genericFiber := Y.geometricFiber_noetherian K
  obtain ⟨C, hc, hC, hleast⟩ := Y.exists_least_control_exception S
  have him (a : Id K) : Y.genericEnd a '' C = C := by
    have := Y.isFinite_genericEnd a
    exact image_eq_of_subset_image (Y.genericEnd a).continuous hc
      (hleast _ ((Y.genericEnd a).isClosedMap _ hc) (hC.off_image a (hsurj a)))
  have hstable (a : Id K) : Set.MapsTo (Y.genericEnd a) C C :=
    Set.mapsTo_iff_image_subset.mpr (him a).le
  let j := Y.restrictGeneric C hstable
  let i := j.baseMap (genericMap K K)
  have hr : Set.range i = C := (Y.range_baseMap_restrictGeneric C hstable).trans hc.closure_eq
  have hj (a : Id K) : Function.Surjective (j.model.geometricEnd K a) := by
    apply (j.baseEnd_surjective_iff (genericMap K K) a).mpr
    rw [hr]
    exact him a
  refine hC.mono ?_
  intro P _ hP
  obtain ⟨z, _⟩ := hr.ge hP
  obtain ⟨V, hV, ht⟩ := hlocal j (Y.restrictGeneric_reduced C hstable) inferInstance hj ⟨z⟩
  let D := i '' (V : Set j.model.genericFiber)ᶜ
  have hd : IsClosed D := i.isClosedMap _ V.isOpen.isClosed_compl
  have hD : Y.Controlled S {P | Y.supportPoint P ∉ D} := by
    refine (hC.union (ht.push j)).mono ?_
    intro Q hQ
    by_cases h : Y.supportPoint Q ∈ C
    · obtain ⟨R, rfl⟩ := (j.mem_range_push_iff_supportPoint Q).mpr (hr.ge h)
      right
      refine ⟨R, ?_, rfl⟩
      by_contra hn
      exact hQ ⟨_, hn, (j.supportPoint_push R).symm⟩
    · exact Or.inl h
  obtain ⟨x, hx⟩ := Set.nonempty_coe_sort.mp hV
  obtain ⟨y, hy, he⟩ := hleast D hd hD (hr.le (Set.mem_range_self x))
  exact hy ((i.isEmbedding.injective he).symm ▸ hx)

#print axioms image_eq_of_subset_image
#print axioms Controlled.off_image
#print axioms exists_least_control_exception
#print axioms controlled_of_closedSubsystem_open
end Model
end TorsionFields.Geometry
