import Research.Geometry.CoprimeLiftingDegree
import Research.Geometry.PointFiber

/-! Coprime lifting (`proper-exact`, Lemma `coprime`). We work on the inverse
images of an affine neighbourhood of the common value. Specialization from the
absolute integral closure accounts for the points above the branch locus too. -/
noncomputable section
namespace TorsionFields.Geometry.CoprimeLifting
open AlgebraicGeometry CategoryTheory
universe u

variable {k Ω : Type u} [Field k] [Field Ω] {X Y Z W : Scheme.{u}}

private def ev (P : Spec (CommRingCat.of Ω) ⟶ X) (U : X.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    Γ(X, U) ⟶ CommRingCat.of Ω :=
  P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom

private lemma ev_congr {P Q : Spec (CommRingCat.of Ω) ⟶ X} (e : P = Q)
    {U : X.Opens} {h : ⊤ ≤ P ⁻¹ᵁ U} {h' : ⊤ ≤ Q ⁻¹ᵁ U} : ev P U h = ev Q U h' := by
  subst Q
  rfl

private lemma ev_comp (P : Spec (CommRingCat.of Ω) ⟶ X) (f : X ⟶ Z) (U : Z.Opens)
    (h : ⊤ ≤ P ⁻¹ᵁ (f ⁻¹ᵁ U)) :
    f.app U ≫ ev P (f ⁻¹ᵁ U) h = ev (P ≫ f) U h := by
  unfold ev
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE_assoc]

private lemma map_ev_fromSpec (P : Spec (CommRingCat.of Ω) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : Spec.map (ev P U h) ≫ hU.fromSpec = P := by
  rw [ev, Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

private lemma lift_agrees (a : W ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    {T : W.Opens} (hT : IsAffineOpen T) (e : T ≤ a ⁻¹ᵁ U)
    (u : Spec (CommRingCat.of Ω) ⟶ X) (hu : ⊤ ≤ u ⁻¹ᵁ U) (w : Γ(W, T) →+* Ω)
    (hw : w.comp (a.appLE U T e).hom = (ev u U hu).hom) :
    (Spec.map (CommRingCat.ofHom w) ≫ hT.fromSpec) ≫ a = u := by
  have hw' : a.appLE U T e ≫ CommRingCat.ofHom w = ev u U hu := CommRingCat.hom_ext hw
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec a hU hT e,
    ← Spec.map_comp_assoc, hw', map_ev_fromSpec]

private lemma infinite_image [Infinite k] (π : Z ⟶ Spec (CommRingCat.of k)) (U : Z.Opens)
    (q : Γ(Z, U) →+* Ω) : (Set.range q).Infinite := by
  let r := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ U le_top).hom
  apply (Set.infinite_range_of_injective (q.comp r).injective).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨r x, rfl⟩

variable [IsIntegral Z] [IsIntegral X] [IsIntegral Y] [IsIntegral W]
  [Infinite k] [IsAlgClosed Ω]

/-- A commutative square of finite dominant morphisms into an integral normal
scheme over an infinite field is surjective on compatible geometric points
when the two degrees into the base are coprime. The three covering schemes
need only be integral. -/
theorem square (π : Z ⟶ Spec (CommRingCat.of k))
    (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (f : X ⟶ Z) (h : Y ⟶ Z) (a : W ⟶ X) (b : W ⟶ Y)
    [IsFinite f] [IsFinite h] [IsFinite a] [IsDominant f] [IsDominant h]
    [IsDominant a] [IsDominant b]
    (sq : a ≫ f = b ≫ h) (cop : (degree f).Coprime (degree h))
    (u : Spec (CommRingCat.of Ω) ⟶ X) (v : Spec (CommRingCat.of Ω) ⟶ Y)
    (uv : u ≫ f = v ≫ h) :
    ∃ w : Spec (CommRingCat.of Ω) ⟶ W, w ≫ a = u ∧ w ≫ b = v := by
  let x : Spec (CommRingCat.of Ω) := default
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (u ≫ f) x ∈ (⊤ : Z.Opens) from trivial)
  have hu : ⊤ ≤ u ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    intro y _
    rw [Subsingleton.elim y x]
    exact hx
  have hv : ⊤ ≤ v ⁻¹ᵁ (h ⁻¹ᵁ U) := by
    intro y _
    rw [Subsingleton.elim y x]
    rwa [uv] at hx
  let T := (a ≫ f) ⁻¹ᵁ U
  have et : T ≤ b ⁻¹ᵁ (h ⁻¹ᵁ U) := by unfold T; rw [sq]; exact le_rfl
  have : Nonempty U := ⟨_, hx⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨_, show f (u x) ∈ U from hx⟩
  have : Nonempty (h ⁻¹ᵁ U) := ⟨v x, hv (show x ∈ (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial)⟩
  have : Nonempty T := by
    refine ⟨genericPoint W, ?_⟩
    change (a ≫ f) (genericPoint W) ∈ U
    rw [map_generic]
    exact ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hX := hU.preimage f
  have hY := hU.preimage h
  have hT := hU.preimage (a ≫ f)
  have := normal_sections hn hU
  have := functionField_isFractionRing_of_isAffineOpen Z U hU
  have := functionField_isFractionRing_of_isAffineOpen X _ hX
  have := functionField_isFractionRing_of_isAffineOpen Y _ hY
  have := functionField_isFractionRing_of_isAffineOpen W _ hT
  have ha : (functionFieldHom a).hom.comp (functionFieldHom f).hom =
      (functionFieldHom (a ≫ f)).hom := congrArg CommRingCat.Hom.hom (functionFieldHom_comp a f).symm
  have hb : (functionFieldHom b).hom.comp (functionFieldHom h).hom =
      (functionFieldHom (a ≫ f)).hom := by
    have e : functionFieldHom h ≫ functionFieldHom b = functionFieldHom (a ≫ f) := by
      simp only [← functionFieldHom_comp, sq]
    exact congrArg CommRingCat.Hom.hom e
  have e : f.app U ≫ ev u _ hu = h.app U ≫ ev v _ hv := by
    rw [ev_comp, ev_comp]
    exact ev_congr uv
  obtain ⟨w, hw, hw'⟩ := affine (f.app U).hom (h.app U).hom ((a ≫ f).app U).hom
    (a.appLE (f ⁻¹ᵁ U) T le_rfl).hom (b.appLE (h ⁻¹ᵁ U) T et).hom
    (f.finite_app U hU) (h.finite_app U hU) ((a ≫ f).finite_app U hU)
    (functionFieldHom f).hom (functionFieldHom h).hom (functionFieldHom (a ≫ f)).hom
    (functionFieldHom a).hom (functionFieldHom b).hom ha hb
    (functionFieldHom_app f U) (functionFieldHom_app h U) (functionFieldHom_app (a ≫ f) U)
    (functionFieldHom_appLE a _ T le_rfl) (functionFieldHom_appLE b _ T et) cop
    (ev u _ hu).hom (ev v _ hv).hom (congrArg CommRingCat.Hom.hom e) (infinite_image π U _)
  exact ⟨Spec.map (CommRingCat.ofHom w) ≫ hT.fromSpec,
    lift_agrees a hX hT le_rfl u hu w hw, lift_agrees b hY hT et v hv w hw'⟩

/-- Coprime lifting for every iterate. In particular this applies to proper
normal varieties over algebraically closed fields; properness is unnecessary. -/
theorem lift (π : X ⟶ Spec (CommRingCat.of k))
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f h : End X) [IsFinite f] [IsFinite h] [IsDominant f] [IsDominant h]
    (comm : f ≫ h = h ≫ f) (cop : (degree f).Coprime (degree h)) (n : ℕ)
    (u v : Spec (CommRingCat.of Ω) ⟶ X) (uv : u ≫ f ^ n = v ≫ h) :
    ∃ w : Spec (CommRingCat.of Ω) ⟶ X, w ≫ h = u ∧ w ≫ f ^ n = v := by
  have hcomm : Commute f h := comm.symm
  exact square π hn (f ^ n) h h (f ^ n) (hcomm.pow_left n).eq
    (by rw [degree_pow]; exact cop.pow_left n) u v uv

/-- At a fixed point of `h`, the action of `h` permutes every inverse fiber
of every iterate of `f`, on actual field-valued points. -/
theorem permutes (π : X ⟶ Spec (CommRingCat.of k))
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f h : End X) [IsFinite f] [IsFinite h] [IsDominant f] [IsDominant h]
    (comm : f ≫ h = h ≫ f) (cop : (degree f).Coprime (degree h)) (n : ℕ)
    (b : Spec (CommRingCat.of Ω) ⟶ X) (hb : b ≫ h = b) :
    Set.BijOn (fun u => u ≫ h) {u | u ≫ f ^ n = b} {u | u ≫ f ^ n = b} := by
  let S := {u : Spec (CommRingCat.of Ω) ⟶ X | u ≫ f ^ n = b}
  have hc : h ≫ (f ^ n) = (f ^ n) ≫ h := (Commute.pow_left (show Commute f h from comm.symm) n).eq
  have hm : Set.MapsTo (fun u => u ≫ h) S S := by
    intro u hu
    change (u ≫ h) ≫ f ^ n = b
    rw [Category.assoc, hc, ← Category.assoc, show u ≫ f ^ n = b from hu, hb]
  have hs : Set.SurjOn (fun u => u ≫ h) S S := by
    intro u hu
    obtain ⟨w, hw, hw'⟩ := lift π hn f h comm cop n u b
      ((show u ≫ f ^ n = b from hu).trans hb.symm)
    exact ⟨w, hw', hw⟩
  have : S.Finite := finite_point_fiber (f ^ n) b
  exact (this.surjOn_iff_bijOn_of_mapsTo hm).mp hs

end TorsionFields.Geometry.CoprimeLifting

#print axioms TorsionFields.Geometry.CoprimeLifting.square
#print axioms TorsionFields.Geometry.CoprimeLifting.lift
#print axioms TorsionFields.Geometry.CoprimeLifting.permutes
