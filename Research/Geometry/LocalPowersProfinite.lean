import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section
namespace TorsionFields.Geometry
open scoped Classical

namespace LocalPowers

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- In a finite quotient of the ambient group, the image of a subgroup whose
powers vanish lies in the power kernel. This kernel has the same size as the
power cokernel, which is itself a quotient of the ambient power cokernel. -/
private lemma index_comap_dvd (f : G →* A) (m : ℕ) {N : Subgroup A} [Finite (A ⧸ N)]
    (hN : ((powMonoidHom (α := A) m).comp f).range ≤ N) :
    (N.comap f).index ∣ (powMonoidHom (α := A) m).range.index := by
  let q := QuotientGroup.mk' N
  let p := powMonoidHom (α := A ⧸ N) m
  have hk : (q.comp f).range ≤ p.ker := by
    rintro _ ⟨x, rfl⟩
    change q (f x) ^ m = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hN ⟨x, rfl⟩)
  have hp : (powMonoidHom (α := A) m).range ≤ p.range.comap q := by
    rintro _ ⟨x, rfl⟩
    exact ⟨q x, (map_pow q x m).symm⟩
  have he : N.comap f = (q.comp f).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rw [he, Subgroup.index_ker]
  refine (Subgroup.card_dvd_of_le hk).trans ?_
  rw [← Subgroup.index_range, ← p.range.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
  exact Subgroup.index_dvd_of_le hp

private lemma le_of_index_le {H J : Subgroup G} [H.FiniteIndex] [J.FiniteIndex]
    (h : H ≤ J) (hi : H.index ≤ J.index) : J ≤ H := by
  apply Subgroup.relIndex_eq_one.mp
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := J)))
  rw [Subgroup.relIndex_mul_index h, one_mul]
  exact le_antisymm hi (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (Subgroup.index_dvd_of_le h))

section Profinite

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

/-- A compact subgroup of a profinite abelian group has power index dividing
that of the ambient group. The open overgroups of the image of the powers
have bounded pullback index, so a maximal index already detects every coset. -/
theorem index_pow_dvd_of_injective (f : G →* A) (hf : Continuous f)
    (hi : Function.Injective f) (m : ℕ) :
    (powMonoidHom (α := G) m).range.index ∣ (powMonoidHom (α := A) m).range.index := by
  by_cases h : (powMonoidHom (α := A) m).range.index = 0
  · rw [h]; exact dvd_zero _
  let P : ClosedSubgroup A := ⟨((powMonoidHom (α := A) m).comp f).range,
    (isCompact_range (hf.pow m)).isClosed⟩
  let T := {N : Subgroup A | IsOpen (N : Set A) ∧ P.toSubgroup ≤ N}
  let d := fun N : Subgroup A => (N.comap f).index
  have hb : BddAbove (d '' T) := by
    refine ⟨(powMonoidHom (α := A) m).range.index, ?_⟩
    rintro _ ⟨N, hN, rfl⟩
    have : Finite (A ⧸ N) := N.quotient_finite_of_isOpen hN.1
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (index_comap_dvd f m hN.2)
  have ht : T.Nonempty := ⟨⊤, isOpen_univ, le_top⟩
  obtain ⟨N, hN, hmax⟩ := Nat.sSup_mem (ht.image d) hb
  have : Finite (A ⧸ N) := N.quotient_finite_of_isOpen hN.1
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine dvd_trans (Subgroup.index_dvd_of_le (H := N.comap f) ?_) (index_comap_dvd f m hN.2)
  intro x hx
  have hx' : f x ∈ P.toSubgroup := by
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open P, Subgroup.mem_sInf]
    intro M hM
    have hint : N ⊓ M ∈ T := ⟨hN.1.inter hM.1, le_inf hN.2 hM.2⟩
    have hm : d (N ⊓ M) ≤ d N := hmax.symm ▸ le_csSup hb (Set.mem_image_of_mem d hint)
    have : Finite (A ⧸ M) := M.quotient_finite_of_isOpen hM.1
    have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (le_of_index_le (Subgroup.comap_mono inf_le_left) hm hx).2
  obtain ⟨y, hy⟩ := hx'
  exact ⟨y, hi ((map_pow f y m).trans hy)⟩

theorem finiteIndex_pow_of_injective (f : G →* A) (hf : Continuous f)
    (hi : Function.Injective f) {m : ℕ} (hm : (powMonoidHom (α := A) m).range.FiniteIndex) :
    (powMonoidHom (α := G) m).range.FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero hm.index_ne_zero (index_pow_dvd_of_injective f hf hi m)⟩

end Profinite

/-- Finite products of possibly different groups with finite power index. -/
theorem finiteIndex_pow_pi {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommGroup (B i)]
    {m : ℕ} (h : ∀ i, (powMonoidHom (α := B i) m).range.FiniteIndex) :
    (powMonoidHom (α := ∀ i, B i) m).range.FiniteIndex := by
  let U := fun i => (powMonoidHom (α := B i) m).range.comap (Pi.evalMonoidHom B i)
  have : (⨅ i, U i).FiniteIndex := Subgroup.finiteIndex_iInf fun i => by
    have := h i
    exact inferInstanceAs ((powMonoidHom (α := B i) m).range.comap (Pi.evalMonoidHom B i)).FiniteIndex
  apply Subgroup.finiteIndex_of_le (H := ⨅ i, U i)
  intro x hx
  have he (i : ι) : ∃ y : B i, y ^ m = x i := Subgroup.mem_iInf.mp hx i
  choose y hy using he
  exact ⟨y, funext hy⟩

/-- No continuity requirement on the homomorphism or topology on the target. -/
theorem finite_range_of_pow_eq_one {D : Type*} [Group D] (g : G →* D) {m : ℕ}
    (hm : (powMonoidHom (α := G) m).range.FiniteIndex) (hg : ∀ x, g x ^ m = 1) :
    Finite g.range := by
  have hk : g.ker.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := (powMonoidHom (α := G) m).range)
    rintro _ ⟨x, rfl⟩
    exact MonoidHom.mem_ker.mpr ((map_pow g x m).trans (hg x))
  apply Nat.finite_of_card_ne_zero
  rw [← Subgroup.index_ker]
  exact hk.index_ne_zero

#print axioms index_pow_dvd_of_injective
#print axioms finiteIndex_pow_pi
#print axioms finite_range_of_pow_eq_one
end LocalPowers
end TorsionFields.Geometry
