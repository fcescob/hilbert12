import Research.Geometry.InverseJetSchemeModel

/-! Return from local jets to inverse points over a different field. The
field of the inverse point and the local fraction field need only have
compatible embeddings of the field of definition of the section. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum
open scoped TensorProduct

variable {D E F : Type} [Field D] [Field E] [Field F]

/-- A residue field of the tensor product accommodates both specified
embeddings of `D`, without any algebraicity restriction on either side. -/
private lemma common_target (i : D →+* E) (e : D →+* F) :
    ∃ (L : Type) (_ : Field L) (s : E →+* L) (t : F →+* L), s.comp i = t.comp e := by
  let : Algebra D E := i.toAlgebra
  let : Algebra D F := e.toAlgebra
  let a : E →ₐ[D] E ⊗[D] F := Algebra.TensorProduct.includeLeft
  let b : F →ₐ[D] E ⊗[D] F := Algebra.TensorProduct.includeRight
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (E ⊗[D] F)
  let := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  exact ⟨_, inferInstance, q.comp a.toRingHom, q.comp b.toRingHom,
    RingHom.ext fun x => congrArg q ((a.commutes x).trans (b.commutes x).symm)⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K D] [Algebra K E]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)] [IsPrecomplete (maximalIdeal O) O]
  [Algebra O F] [IsFractionRing O F] {Y : Model K} [IsProper Y.π]
  {g : Spec (CommRingCat.of O) ⟶ Base K} {v : Place K} {r : ℕ}
  [IsReduced (pullback Y.π g)] [IsDominant (Y.baseEnd g (primeId v ^ r))]
  {z : Spec (CommRingCat.of O) ⟶ pullback Y.π g} {y : ↥(pullback Y.π g)}
  {ι : Type*} {l : Filter ι} {a : ι → Id K}
  {Z : Y.Pt D} {P : Y.Pt E} {i : D →ₐ[K] E} {e : D →+* F}

/-- Eventual fixation on the geometric inverse tower of the return. In
particular `E` can be a finite extension of the field of definition, or `ℂ`;
no embedding of the completion into `E` has been assumed. -/
theorem eventually_act_of_jets_on_geometric_inverse
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩) (hr : 0 < r)
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
    (hzZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = sp e ≫ Z.val)
    (hy : z (closedPoint O) = y) (ha : ∀ k, Y.baseEnd g (a k) y = y)
    (h : JetsTendstoId (sectionPrime z y hy) l (fun k => loop (Y.baseEnd g (a k)) y (ha k)))
    {n : ℕ} (hP : Y.act ((primeId v ^ r) ^ n) P = Y.change i Z) :
    ∀ᶠ k in l, Y.act (a k) P = P := by
  obtain ⟨L, _, s, t, hs⟩ := common_target i.toRingHom e
  let : Algebra K L := (s.comp (algebraMap K E)).toAlgebra
  let u : E →ₐ[K] L := ⟨s, fun _ => rfl⟩
  have he : (Y.act ((primeId v ^ r) ^ n) (Y.change u P)).val =
      sp (t.comp (algebraMap O F)) ≫ z ≫ pullback.fst Y.π g := by
    rw [← Y.change_act, hP]
    change sp s ≫ sp i.toRingHom ≫ Z.val = _
    rw [← Category.assoc, ← sp_comp, hs, sp_comp, Category.assoc, ← hzZ, sp_comp, Category.assoc]
  have hj := t.injective.comp (IsFractionRing.injective O F)
  filter_upwards [eventually_act_of_jets_on_inverse hv hz hzf hy ha h
    (j := t.comp (algebraMap O F)) hj he hr] with k hk
  apply Y.change_injective u
  rwa [Y.change_act]

#print axioms eventually_act_of_jets_on_geometric_inverse
end TorsionFields.Geometry.Model
