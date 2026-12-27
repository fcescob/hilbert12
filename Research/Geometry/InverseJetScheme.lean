import Research.Geometry.InverseJetReturn
import Research.Geometry.SchemeJets

/-! Return from generic jets to actual inverse points. Closedness of the finite
return and its singleton special fibre put every such point in the image of
the special stalk. In particular a field-valued point can be used directly,
without first choosing an extension of the valuation. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory Filter IsLocalRing PrimeSpectrum
open ReturnComparison Rigidity.InverseSpectrum

variable {X : Scheme.{0}} {f : X ⟶ X} {y : X} {n : ℕ}
  {A : Type} [CommRing A] {P : Spec (CommRingCat.of A) ⟶ X}

private lemma specializes_of_pow [IsFinite f] (hs : f ⁻¹' {y} = {y}) {x : X}
    (h : (show X ⟶ X from End.of f ^ n) x ⤳ y) : x ⤳ y := by
  induction n generalizing x with
  | zero => rw [pow_zero, End.one_def] at h; exact h
  | succ n ih =>
    rw [pow_succ, End.mul_def, Scheme.Hom.comp_apply] at h
    obtain ⟨b, hb, he⟩ := f.isClosedMap.specializingMap (a := x) (ih h)
    have he' : b ∈ ({y} : Set X) := by rw [← hs]; exact he
    exact (show b = y from he') ▸ hb

/-- Pullbacks act by composition on the evaluation of germs. -/
lemma sp_eval_loop (e : X.presheaf.stalk y →+* A) (hf : f y = y) :
    sp (e.comp (loop f y hf)) ≫ X.fromSpecStalk y =
      (sp e ≫ X.fromSpecStalk y) ≫ f := by
  rw [sp_comp, Category.assoc, loop_fromSpecStalk, Category.assoc]

private lemma sp_eval_loop_pow (e : X.presheaf.stalk y →+* A) (hf : f y = y) (n : ℕ) :
    sp (e.comp (loop f y hf ^ n)) ≫ X.fromSpecStalk y =
      (sp e ≫ X.fromSpecStalk y) ≫ End.of f ^ n := by
  induction n generalizing e with
  | zero => rw [pow_zero, pow_zero, End.one_def, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, ← RingHom.comp_assoc, ih, sp_eval_loop,
      pow_succ, End.mul_def, Category.assoc (sp e ≫ _)]

variable {O : Type} [CommRing O] {z : Spec (CommRingCat.of O) ⟶ X}

/-- Properness of the finite iterate supplies an integral inverse point over
any valuation ring extending the base, even without properness of `X`. -/
theorem exists_integral_inverse [IsFinite f] [IsDomain A] [ValuationRing A]
    {L : Type} [Field L] [Algebra A L] [IsFractionRing A L] (j : O →+* A)
    {G : Spec (CommRingCat.of L) ⟶ X}
    (hG : G ≫ End.of f ^ n = sp (algebraMap A L) ≫ sp j ≫ z) :
    ∃ B : Spec (CommRingCat.of A) ⟶ X,
      sp (algebraMap A L) ≫ B = G ∧ B ≫ End.of f ^ n = sp j ≫ z := by
  have hfin (k : ℕ) : IsFinite (End.of f ^ k) := by
    induction k with
    | zero => rw [pow_zero, End.one_def]; infer_instance
    | succ k ih => rw [pow_succ, End.mul_def]; infer_instance
  have := hfin n
  let S : ValuativeCommSq (End.of f ^ n) := ⟨A, L, G, sp j ≫ z, ⟨hG⟩⟩
  have ex := (UniversallyClosed.eq_valuativeCriterion.le _ _ (End.of f ^ n) inferInstance).1
  obtain ⟨⟨B, hB, hB'⟩⟩ : S.commSq.HasLift := ex S
  exact ⟨B, hB, hB'⟩

variable [IsLocalRing O] [IsDomain O] [IsLocalRing A] [IsDomain A] {j : O →+* A}

/-- The kernel of evaluation at an actual inverse point belongs to the
stalk's inverse orbit. The base embedding need not be local. -/
theorem exists_inverse_eval [IsFinite f] (hs : f ⁻¹' {y} = {y}) (hf : f y = y)
    (hy : z (closedPoint O) = y) (hj : Function.Injective j)
    (hP : P ≫ End.of f ^ n = sp j ≫ z) :
    ∃ e : X.presheaf.stalk y →+* A, sp e ≫ X.fromSpecStalk y = P ∧
      (⟨RingHom.ker e, RingHom.ker_isPrime _⟩ : PrimeSpectrum (X.presheaf.stalk y)) ∈
        inverseOrbit (loop f y hf) (sectionPrime z y hy) := by
  have hspec : P (closedPoint A) ⤳ y := by
    apply specializes_of_pow (n := n) hs
    change (P ≫ End.of f ^ n) (closedPoint A) ⤳ y
    rw [hP, ← hy]
    exact (specializes_closedPoint (sp j (closedPoint A))).map z.continuous
  let e := (X.presheaf.stalkSpecializes hspec ≫ Scheme.stalkClosedPointTo P).hom
  have he : sp e ≫ X.fromSpecStalk y = P := by
    rw [sp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have heq : e.comp (loop f y hf ^ n) = j.comp (sectionEval z y hy) := by
    apply sp_inj
    rw [← cancel_mono (X.fromSpecStalk y), sp_eval_loop_pow, he, hP, sp_comp,
      Category.assoc, sp_sectionEval]
  refine ⟨e, he, n, ?_⟩
  rw [← comap_pow]
  apply PrimeSpectrum.ext
  change RingHom.ker (e.comp (loop f y hf ^ n)) = RingHom.ker (sectionEval z y hy)
  rw [heq, RingHom.ker_comp_of_injective _ hj]

variable [IsPrecomplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [IsLocallyNoetherian X] [IsReduced X] [IsFinite f] [IsDominant f]
  {π : X ⟶ Spec (CommRingCat.of O)} {ι : Type*} {l : Filter ι} {U : ι → (X ⟶ X)}

/-- On a singleton special fibre, convergence on generic jets determines
every recurring image of any inverse point. No étaleness or irreducibility
is needed, and the varying endomorphisms need only fix the special point. -/
theorem eq_of_jets_on_inverse (ho : f ≫ π = π) (hs : f ⁻¹' {y} = {y})
    (hz : z ≫ π = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
    (hU : ∀ i, U i y = y)
    (h : JetsTendstoId (sectionPrime z y hy) l (fun i => loop (U i) y (hU i)))
    (hj : Function.Injective j) (hP : P ≫ End.of f ^ n = sp j ≫ z)
    {B : Spec (CommRingCat.of A) ⟶ X} (hB : ∃ᶠ i in l, P ≫ U i = B) : B = P := by
  have hf : f y = y := by
    change y ∈ f ⁻¹' {y}
    rw [hs]; exact Set.mem_singleton _
  obtain ⟨e, he, hpe⟩ := exists_inverse_eval hs hf hy hj hP
  let : Algebra O (X.presheaf.stalk y) := (stalkBase π y).toAlgebra
  have := finite_stalk_residue hy
  have := sectionPrime_finite (π := π) (y := y) rfl hz hy
  obtain ⟨k, hk⟩ := hB.exists
  have he' : e.comp (loop (U k) y (hU k)) = e := by
    refine eq_on_inverse_of_jets O (loop_finite f y hf hs) (loop_injective f y hf hs)
      (loop_stalkBase ho hf) (sectionPrime_fixed hzf hy hf) h hpe e rfl ?_
    refine hB.mono fun i hi => sp_inj ?_
    rw [← cancel_mono (X.fromSpecStalk y), sp_eval_loop, sp_eval_loop, he, hi, hk]
  rw [← hk, ← he, ← sp_eval_loop e (hU k), he']

variable {p : O} {Q : ℕ}

theorem Reduces.eq_of_jets_on_inverse (hr : Reduces π f p Q) (hp : p ∈ maximalIdeal O)
    (hz : z ≫ π = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
    (hU : ∀ i, U i y = y)
    (h : JetsTendstoId (sectionPrime z y hy) l (fun i => loop (U i) y (hU i)))
    (hj : Function.Injective j) (hP : P ≫ End.of f ^ n = sp j ≫ z)
    {B : Spec (CommRingCat.of A) ⟶ X} (hB : ∃ᶠ i in l, P ≫ U i = B) : B = P := by
  have hy' : π y = closedPoint O := by
    rw [← hy]
    exact congrArg (fun g : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O) =>
      g (closedPoint O)) hz
  have hs : p ∈ (π y).asIdeal := by rw [hy']; exact hp
  exact Disk.eq_of_jets_on_inverse hr.over (hr.preimage_singleton hs) hz hzf hy hU h hj hP hB

theorem Reduces.eq_of_jets_on_section (hr : Reduces π f p Q) (hp : p ∈ maximalIdeal O)
    (hz : z ≫ π = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
    (hU : ∀ i, U i y = y)
    (h : JetsTendstoId (sectionPrime z y hy) l (fun i => loop (U i) y (hU i)))
    {T B : Spec (CommRingCat.of O) ⟶ X} (hT : T ≫ End.of f ^ n = z)
    (hB : ∃ᶠ i in l, T ≫ U i = B) : B = T := by
  refine hr.eq_of_jets_on_inverse hp hz hzf hy hU h (j := RingHom.id O)
    (n := n) Function.injective_id ?_ hB
  rw [hT, show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _, Category.id_comp]

#print axioms exists_integral_inverse
#print axioms exists_inverse_eval
#print axioms eq_of_jets_on_inverse
#print axioms Reduces.eq_of_jets_on_inverse
#print axioms Reduces.eq_of_jets_on_section
end TorsionFields.Geometry.Disk
