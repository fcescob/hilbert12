import Research.Geometry.FixedLiftRing
import Research.Geometry.InverseEvaluation

/-! Unique Frobenius-fixed sections in inhabited residue disks, without smoothness. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum ReturnComparison

variable {O : Type} [CommRing O] [IsLocalRing O] {X : Scheme.{0}}
  {π : X ⟶ Spec (CommRingCat.of O)} {f : X ⟶ X} {p : O} {Q : ℕ}
  {w z : Spec (CommRingCat.of O) ⟶ X}

/-- For sections, agreement of the closed points already gives agreement as
residue-field-valued points. -/
theorem section_reduction_iff (hw : w ≫ π = 𝟙 _) (hz : z ≫ π = 𝟙 _) :
    sp (residue O) ≫ w = sp (residue O) ≫ z ↔ w (closedPoint O) = z (closedPoint O) := by
  constructor
  · intro h
    have e := congrArg (fun u : Spec (CommRingCat.of (ResidueField O)) ⟶ X ↦
      u (closedPoint (ResidueField O))) h
    change w (comap (residue O) _) = z (comap (residue O) _) at e
    rwa [comap_closedPoint] at e
  · intro h
    let y := z (closedPoint O)
    have he : (residue O).comp (sectionEval w y h) = (residue O).comp (sectionEval z y rfl) := by
      apply RingHom.ext
      intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact retractions_congr (stalkBase π y) _ _ (sectionEval_stalkBase hw h)
        (sectionEval_stalkBase hz rfl) a
    have e : sp ((residue O).comp (sectionEval w y h)) ≫ X.fromSpecStalk y =
        sp ((residue O).comp (sectionEval z y rfl)) ≫ X.fromSpecStalk y := by rw [he]
    rwa [sp_comp, sp_comp, Category.assoc, Category.assoc, sp_sectionEval, sp_sectionEval] at e

/-- At the reduction of a section a base-preserving map fixing the underlying
point automatically acts trivially on its residue field, for any residue field. -/
theorem loop_residue_of_section (ho : f ≫ π = π) (hz : z ≫ π = 𝟙 _) {y : X}
    (hy : z (closedPoint O) = y) (hf : f y = y) :
    ResidueField.map (loop f y hf) = RingHom.id (ResidueField (X.presheaf.stalk y)) := by
  let e := sectionEval z y hy
  have he : ∀ r, e (stalkBase π y r) = r := sectionEval_stalkBase hz hy
  apply RingHom.ext
  intro a
  obtain ⟨a, rfl⟩ := residue_surjective a
  apply (ResidueField.map e).injective
  rw [ResidueField.map_residue, ResidueField.map_residue, RingHom.id_apply,
    ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact retractions_congr (stalkBase π y) (e.comp (loop f y hf)) e
    (fun r ↦ by rw [RingHom.comp_apply, loop_stalkBase ho, he]) he a

namespace Reduces

/-- The full affine-test condition itself forces the residue characteristic to
divide `Q`: compare linear terms in the polynomial identity `(T+1)^Q = T^Q+1`. -/
theorem natCast_mem_of_section (h : Reduces π f p Q) (hp : p ∈ maximalIdeal O)
    (hQ : 1 < Q) (hz : z ≫ π = 𝟙 _) : (Q : O) ∈ maximalIdeal O := by
  let k := ResidueField O
  let i : O →+* Polynomial k := Polynomial.C.comp (residue O)
  have hip : i p = 0 := by
    rw [show i = Polynomial.C.comp (residue O) from rfl, RingHom.comp_apply,
      (residue_eq_zero_iff _).mpr hp, map_zero]
  obtain ⟨F, hF, -⟩ := h.affine _ i hip (sp i ≫ z) (by rw [Category.assoc, hz, Category.comp_id])
  have hadd : (Polynomial.X + 1 : Polynomial k) ^ Q = Polynomial.X ^ Q + 1 := by
    rw [← hF, map_add, hF, map_one]
  have hc := congrArg (fun u : Polynomial k ↦ u.coeff 1) hadd
  rw [← residue_eq_zero_iff, map_natCast]
  simpa only [Polynomial.coeff_X_add_one_pow, Nat.choose_one_right, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, ite_eq_right hQ.ne, Polynomial.coeff_one, ite_eq_right one_ne_zero,
    add_zero] using hc

variable [IsAdicComplete (maximalIdeal O) O]

/-- The closed point of any section supports exactly one fixed section.
Only completeness of the local base and the Frobenius congruence are used. -/
theorem existsUnique_fixed_section_point (h : Reduces π f p Q) (hp : p ∈ maximalIdeal O)
    (hQ : 1 < Q) (hz : z ≫ π = 𝟙 _) :
    ∃! w : Spec (CommRingCat.of O) ⟶ X,
      w ≫ π = 𝟙 _ ∧ w ≫ f = w ∧ w (closedPoint O) = z (closedPoint O) := by
  let y := z (closedPoint O)
  have hy : π y = closedPoint O :=
    congrArg (fun u : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O) ↦ u (closedPoint O)) hz
  have hf : f y = y := h.apply_eq (by rw [hy]; exact hp)
  obtain ⟨d, ⟨hd, hr, hfix⟩, hu⟩ := existsUnique_fixed_retraction hp (h.natCast_mem_of_section hp hQ hz)
    (stalkBase π y) (loop f y hf) (loop_stalkBase h.over hf) (h.loop_congr hf)
    (sectionEval z y rfl) (sectionEval_stalkBase hz rfl)
  refine ⟨sp d ≫ X.fromSpecStalk y, ⟨?_, ?_, ?_⟩, ?_⟩
  · have he : d.comp (stalkBase π y) = RingHom.id O := RingHom.ext hr
    rw [Category.assoc, ← sp_stalkBase, ← sp_comp, he]
    exact Spec.map_id _
  · rw [Category.assoc, ← loop_fromSpecStalk f y hf, ← Category.assoc]
    change (sp d ≫ sp (loop f y hf)) ≫ _ = _
    rw [← sp_comp, hfix]
  · change X.fromSpecStalk y (comap d (closedPoint O)) = y
    rw [comap_closedPoint, Scheme.fromSpecStalk_closedPoint]
  · rintro w ⟨hw, hwf, hwy⟩
    have he := hu (sectionEval w y hwy)
      ⟨inferInstance, sectionEval_stalkBase hw hwy, sectionEval_loop hwf hwy hf⟩
    rw [← he, sp_sectionEval]

/-- Unique fixed lift of the given residue-field-valued point, provided that
it admits some section. This applies in particular to a complete DVR. -/
theorem existsUnique_fixed_section (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p})
    (hQ : 1 < Q) (hz : z ≫ π = 𝟙 _) :
    ∃! w : Spec (CommRingCat.of O) ⟶ X,
      w ≫ π = 𝟙 _ ∧ w ≫ f = w ∧ sp (residue O) ≫ w = sp (residue O) ≫ z := by
  obtain ⟨w, ⟨hw, hf, he⟩, hu⟩ := h.existsUnique_fixed_section_point
    (by rw [hp]; exact Ideal.subset_span rfl) hQ hz
  refine ⟨w, ⟨hw, hf, (section_reduction_iff hw hz).mpr he⟩, ?_⟩
  rintro v ⟨hv, hvf, hve⟩
  exact hu v ⟨hv, hvf, (section_reduction_iff hv hz).mp hve⟩

theorem existsUnique_fixed_section_card [Finite (ResidueField O)]
    (h : Reduces π f p (Nat.card (ResidueField O))) (hp : maximalIdeal O = Ideal.span {p})
    (hz : z ≫ π = 𝟙 _) :
    ∃! w : Spec (CommRingCat.of O) ⟶ X,
      w ≫ π = 𝟙 _ ∧ w ≫ f = w ∧ sp (residue O) ≫ w = sp (residue O) ≫ z :=
  h.existsUnique_fixed_section hp Finite.one_lt_card hz

#print axioms section_reduction_iff
#print axioms loop_residue_of_section
#print axioms natCast_mem_of_section
#print axioms existsUnique_fixed_section_point
#print axioms existsUnique_fixed_section
#print axioms existsUnique_fixed_section_card
end Reduces
end TorsionFields.Geometry.Disk
