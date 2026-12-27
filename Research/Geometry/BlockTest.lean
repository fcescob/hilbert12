import Research.Geometry.Anchor
import Research.Geometry.NormalAnchorReturns
import Research.Geometry.ExceptionalNormal
import Research.Geometry.Transient
import Research.Geometry.UniformModelOpen

/-! Simultaneous tests on all integral local kernels. The exceptional
rational places are allowed a bounded exponent, not an infinite-index
replacement of their kernels. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter DiagonalKernel
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)

/-- The maximal list admissible for the field of the given model. -/
def admitted (d : ℕ) : Set (Row K) := {B | Allowed d B ∧ rowField B ≤ Y.finiteField}

lemma admitted_le (d : ℕ) : rowFields (Y.admitted d) ≤ Y.finiteField :=
  iSup_le fun _ => iSup_le fun h => h.2

lemma admitted_allowed (d : ℕ) {B : Row K} (h : B ∈ Y.admitted d) :
    B = Set.univ ∨ HalfRow B := h.1.imp_right And.left

/-- A fixed power, simultaneously on every idèle in one block. -/
def BlockTest (S : Set (Row K)) (ℓ : Place ℚ) (e : ℕ) (P : Y.Pt ℂ) : Prop :=
  ∀ u ∈ blockKernel S ℓ, ∀ M : MovingIdeals u, ∀ᶠ n in atTop, Y.act (M.a n ^ e) P = P

def Controlled (S : Set (Row K)) (W : Set (Y.Pt ℂ)) : Prop :=
  (∀ ℓ : Place ℚ, ∃ e : ℕ, 0 < e ∧ ∀ P ∈ W, Y.FiniteOrbit P → Y.BlockTest S ℓ e P) ∧
  ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P ∈ W, Y.FiniteOrbit P → Y.BlockTest S ℓ 1 P

/-- The block of primes is chosen over `ℚ`, not over the coefficient
field of any one point of the orbit. -/
def placesAbove (K : Type) [Field K] [NumberField K] (ℓ : Place ℚ) : Finset (Place K) :=
  (finite_finitePlaceBelow_fibre (L := K) ℓ).toFinset

omit [Algebra K ℂ] in
@[simp] lemma mem_placesAbove {ℓ : Place ℚ} {v : Place K} : v ∈ placesAbove K ℓ ↔
    finitePlaceBelow (K := ℚ) v = ℓ := Set.Finite.mem_toFinset _

variable {Y} {S : Set (Row K)} {ℓ : Place ℚ} {e m : ℕ} {P : Y.Pt ℂ}

lemma BlockTest.dvd (h : Y.BlockTest S ℓ e P) (hdiv : e ∣ m) : Y.BlockTest S ℓ m P := by
  obtain ⟨r,rfl⟩ := hdiv
  intro u hu M
  filter_upwards [h u hu M] with n hn
  rw [pow_mul]
  exact (Y.returnSubmonoid P).pow_mem (show M.a n ^ e ∈ Y.returnSubmonoid P from hn) _

lemma BlockTest.act (h : Y.BlockTest S ℓ e P) (a : Id K) : Y.BlockTest S ℓ e (Y.act a P) := by
  intro u hu M
  filter_upwards [h u hu M] with n hn
  rw [Y.act_comm,hn]

lemma Controlled.mono {W V : Set (Y.Pt ℂ)} (h : Y.Controlled S W) (hv : V ⊆ W) :
    Y.Controlled S V := by
  constructor
  · intro l
    obtain ⟨e,he,h'⟩ := h.1 l
    exact ⟨e,he,fun P hp => h' P (hv hp)⟩
  · exact h.2.mono fun _ h' P hp => h' P (hv hp)

lemma Controlled.union {W V : Set (Y.Pt ℂ)} (h : Y.Controlled S W) (k : Y.Controlled S V) :
    Y.Controlled S (W ∪ V) := by
  constructor
  · intro l
    obtain ⟨e,he,h'⟩ := h.1 l
    obtain ⟨m,hm,k'⟩ := k.1 l
    refine ⟨e*m,Nat.mul_pos he hm,fun P hp ho => ?_⟩
    exact hp.elim (fun hw => (h' P hw ho).dvd (dvd_mul_right _ _))
      (fun hv => (k' P hv ho).dvd (dvd_mul_left _ _))
  · exact (h.2.and k.2).mono fun _ hl P hp ho => hp.elim (fun hw => hl.1 P hw ho)
      (fun hv => hl.2 P hv ho)

lemma Controlled.iUnion {I : Type*} [Finite I] {W : I → Set (Y.Pt ℂ)}
    (h : ∀ i, Y.Controlled S (W i)) : Y.Controlled S (⋃ i, W i) := by
  constructor
  · intro l
    let := Fintype.ofFinite I
    choose e he ht using fun i => (h i).1 l
    refine ⟨∏ i, e i,Finset.prod_pos fun i _ => he i,fun P hp ho => ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact (ht i P hi ho).dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ _))
  · filter_upwards [eventually_all.mpr fun i => (h i).2] with l hl P hp ho
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact hl i P hi ho

lemma DiffId.fixed {A : Level K → Id K} (h : Y.DiffId P ℓ A) :
    ∀ᶠ n in atTop, Y.act (A n) P = P := by
  obtain ⟨_,_,_,_,i,Q,rfl,hQ⟩ := h
  exact hQ.1.mono fun n hn => by rw [← Y.change_act,hn]

#print axioms BlockTest.dvd
#print axioms Controlled.iUnion
end TorsionFields.Geometry.Model
