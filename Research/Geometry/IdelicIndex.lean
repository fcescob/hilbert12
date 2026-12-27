import Research.Geometry.IdelicIndexKernel

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {L P : IntermediateField K ℂ} {D : Subgroup (IdeleGroup K)} {S : Set (Row K)}

/-- The arithmetic reciprocity action on an actual subextension of the maximal
abelian extension, written inside `KAb K` to use normal restriction. -/
def recKOn (hL : L ≤ KAb K) : IdeleGroup K →* Gal((restrict hL)/K) :=
  (AlgEquiv.restrictNormalHom (restrict hL)).comp (recK K)

lemma recKOn_apply (hL : L ≤ KAb K) (u : IdeleGroup K) (x : restrict hL) :
    (recKOn hL u x : KAb K) = recK K u x :=
  AlgEquiv.restrictNormalHom_apply (restrict hL) (recK K u) x

lemma recKOn_eq_one_iff (hL : L ≤ KAb K) (u : IdeleGroup K) :
    recKOn hL u = 1 ↔ Fixes (recK K u) L := by
  constructor
  · intro h x hx
    rw [← recKOn_apply hL u ⟨x, (mem_restrict hL x).mpr hx⟩, h]
    rfl
  · intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((recKOn_apply hL u x).trans (h x ((mem_restrict hL x).mp x.property)))

private lemma finite_map_iff {G H : Type*} [Group G] [Group H] (A : Subgroup G) (f : G →* H) :
    Finite (A.map f) ↔ f.ker.IsFiniteRelIndex A := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.relIndex_ker, Nat.card_ne_zero]
  exact ⟨fun h => ⟨inferInstance, h⟩, And.right⟩

/-- A finite abelian factor bounds the action on `L` of any subgroup fixing `P`. -/
theorem FiniteOver.finite_map_recKOn (h : FiniteOver L P) (hL : L ≤ KAb K) (hP : P ≤ KAb K)
    (hD : ∀ u ∈ D, Fixes (recK K u) P) : Finite (D.map (recKOn hL)) := by
  obtain ⟨H, _, _, he⟩ := h.factor hL hP
  have hH := abelian_le_KAb H
  let e := (liftAlgEquiv (restrict hH)).trans (equivOfEq (lift_restrict hH))
  have : FiniteDimensional K (restrict hH) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have hk : (recKOn hH).ker.IsFiniteRelIndex D := Subgroup.isFiniteRelIndex_of_finiteIndex
  have : ((recKOn hH).ker ⊓ D).IsFiniteRelIndex D := hk.inf inferInstance
  rw [finite_map_iff]
  apply Subgroup.isFiniteRelIndex_of_le_left D (H := (recKOn hH).ker ⊓ D)
  rintro u ⟨hu, hd⟩
  rw [MonoidHom.mem_ker, recKOn_eq_one_iff]
  have hf := (recKOn_eq_one_iff hH u).mp hu
  exact (Fixes.sup hH hP hf (hD u hd)).mono (le_sup_left.trans he.le)

/-- When the image on `L` is finite, one moved element per nonidentity action
suffices to cut out the full kernel. Adjoining these finitely many elements to `P`
therefore contains `L`, without requiring either field to contain the other. -/
theorem finiteOver_of_finite_map_recKOn (hL : L ≤ KAb K) (hP : P ≤ KAb K)
    (hD : ∀ u, Fixes (recK K u) P → u ∈ D) (h : Finite (D.map (recKOn hL))) :
    FiniteOver L P := by
  let M := {σ : D.map (recKOn hL) // σ.val ≠ 1}
  have hm (σ : M) : ∃ x : restrict hL, σ.val.val x ≠ x := by
    by_contra! hfix
    exact σ.property (AlgEquiv.ext hfix)
  choose x hx using hm
  let X := Set.range fun σ : M => ((x σ : KAb K) : ℂ)
  have hX : X ⊆ KAb K := by
    rintro _ ⟨σ, rfl⟩
    exact (x σ).val.property
  let H := adjoin K X
  have hH : H ≤ KAb K := adjoin_le_iff.mpr hX
  have : FiniteDimensional K H :=
    finiteDimensional_adjoin fun _ hz => (abelian_algebraic (mem_KAb.mp (hX hz))).isIntegral
  apply FiniteOver.of_le_sup H
  apply (le_iff_recK_fixes hL (sup_le hH hP)).mpr
  intro u hu
  rw [← recKOn_eq_one_iff hL]
  by_contra hn
  let σ : M := ⟨⟨recKOn hL u, ⟨u, hD u (hu.mono le_sup_right), rfl⟩⟩, hn⟩
  apply hx σ
  apply Subtype.ext
  refine (recKOn_apply hL u (x σ)).trans ?_
  exact (hu.mono le_sup_left) _ (subset_adjoin K X ⟨σ, rfl⟩)

/-- Passing between the full diagonal subgroup and the finite-unit local kernel
does not change whether the induced action is finite. -/
theorem finite_jointDiagonal_iff_finite_localKernel (hL : L ≤ KAb K)
    (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    Finite ((jointDiagonal S).map (recKOn hL)) ↔ Finite ((localKernel S).map (recKOn hL)) := by
  rw [recKOn, ← Subgroup.map_map, ← Subgroup.map_map, finite_map_iff, finite_map_iff]
  exact ⟨fun _ => Subgroup.isFiniteRelIndex_of_le_right _ (localKernel_map_recK_le S),
    fun h => h.trans (localKernel_map_recK_isFiniteRelIndex hS)⟩

/-- The finite relative degree criterion for a product of norm and CM row fields.
The image is taken on `L` itself, not on a preselected finite layer of `L`. -/
theorem finiteOver_rowFields_iff_finite_localKernel (hL : L ≤ KAb K)
    (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    FiniteOver L (rowFields S) ↔ Finite ((localKernel S).map (recKOn hL)) := by
  rw [← finite_jointDiagonal_iff_finite_localKernel hL hS]
  exact ⟨fun h => h.finite_map_recKOn hL (rowFields_le_KAb S)
      (fun u => (mem_jointDiagonal_iff_fixes hS u).mp),
    finiteOver_of_finite_map_recKOn hL (rowFields_le_KAb S)
      (fun u => (mem_jointDiagonal_iff_fixes hS u).mpr)⟩

#print axioms FiniteOver.finite_map_recKOn
#print axioms finiteOver_of_finite_map_recKOn
#print axioms finite_jointDiagonal_iff_finite_localKernel
#print axioms finiteOver_rowFields_iff_finite_localKernel
end TorsionFields.Geometry
