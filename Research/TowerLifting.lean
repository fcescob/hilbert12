import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.NoetherianSpace

/-! Inverse trees of commuting operators. The geometric inputs to lifting are
surjectivity onto the fiber product and a good open in the target. Neither
uniqueness in the fiber product nor global injectivity on that open is needed. -/
namespace TorsionFields.Rigidity.TowerLifting

open Function Set TopologicalSpace
open Function (Commute)

variable {Y : Type*} {f g h : Y → Y} {x y z b : Y}

/-- The root is included, whether or not it is periodic. -/
def Tree (f : Y → Y) (y : Y) : Set Y := {x | ∃ n : ℕ, f^[n] x = y}

theorem root_mem_tree (f : Y → Y) (y : Y) : y ∈ Tree f y := ⟨0, rfl⟩

theorem preimage_tree_subset (f : Y → Y) (y : Y) : f ⁻¹' Tree f y ⊆ Tree f y := by
  rintro x ⟨n, hn⟩
  exact ⟨n + 1, hn⟩

theorem tree_subset_of_preimage_subset {S : Set Y} (hs : f ⁻¹' S ⊆ S) (hy : y ∈ S) :
    Tree f y ⊆ S := by
  rintro x ⟨n, rfl⟩
  induction n generalizing x with
  | zero => exact hy
  | succ n ih => exact hs (ih (x := f x) hy)

theorem mapsTo_tree (hc : Commute f g) (y : Y) : MapsTo g (Tree f y) (Tree f (g y)) := by
  rintro x ⟨n, rfl⟩
  exact ⟨n, hc.iterate_left n x⟩

/-- Surjectivity onto the square's fiber product, with commutation kept separate.
The two legs out of the lift are in the opposite order from the given equality. -/
def CoprimeLift (f g : Y → Y) : Prop :=
  ∀ u v, f u = g v → ∃ w, g w = u ∧ f w = v

namespace CoprimeLift

theorem symm (hl : CoprimeLift f g) : CoprimeLift g f := by
  intro u v e
  obtain ⟨w, hw⟩ := hl v u e.symm
  exact ⟨w, hw.symm⟩

theorem iterate_left (hl : CoprimeLift f g) (n : ℕ) : CoprimeLift f^[n] g := by
  induction n with
  | zero => exact fun _ v e => ⟨v, e.symm, rfl⟩
  | succ n ih =>
    intro u v e
    obtain ⟨w, hw, hw'⟩ := ih (f u) v e
    obtain ⟨t, ht, ht'⟩ := hl u w hw.symm
    exact ⟨t, ht, by rw [iterate_succ_apply, ht', hw']⟩

theorem iterate_right (hl : CoprimeLift f g) (n : ℕ) : CoprimeLift f g^[n] :=
  (hl.symm.iterate_left n).symm

theorem iterate_iterate (hl : CoprimeLift f g) (n m : ℕ) : CoprimeLift f^[n] g^[m] :=
  (hl.iterate_left n).iterate_right m

/-- Every level maps onto the corresponding level, not just into the tree. -/
theorem image_level (hl : CoprimeLift f g) (hc : Commute f g) (n : ℕ) (y : Y) :
    g '' (f^[n] ⁻¹' {y}) = f^[n] ⁻¹' {g y} := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hc.iterate_left n v).trans (congrArg g (show f^[n] v = y from hv))
  · intro hu
    obtain ⟨w, hw, hw'⟩ := hl.iterate_left n u y hu
    exact ⟨w, hw', hw⟩

theorem image_tree (hl : CoprimeLift f g) (hc : Commute f g) (y : Y) :
    g '' Tree f y = Tree f (g y) := by
  refine (mapsTo_tree hc y).image_subset.antisymm ?_
  rintro u ⟨n, hu⟩
  obtain ⟨w, hw, hw'⟩ := hl.iterate_left n u y hu
  exact ⟨w, ⟨n, hw'⟩, hw⟩

private theorem finite_level (hfin : ∀ t, (f ⁻¹' {t}).Finite) (y : Y) (n : ℕ) :
    (f^[n] ⁻¹' {y}).Finite := by
  induction n with
  | zero => exact finite_singleton y
  | succ n ih => exact ih.preimage' (f := f) fun t _ => hfin t

/-- A return map at the root permutes each finite level. -/
theorem bijOn_level (hl : CoprimeLift f g) (hc : Commute f g)
    (hfin : ∀ t, (f ⁻¹' {t}).Finite) {m : ℕ} (hy : IsPeriodicPt g m y) (n : ℕ) :
    BijOn g^[m] (f^[n] ⁻¹' {y}) (f^[n] ⁻¹' {y}) := by
  have hlevel := finite_level hfin y n
  have he := (hl.iterate_right m).image_level (hc.iterate_right m) n y
  rw [hy.isFixedPt.eq] at he
  exact (hlevel.surjOn_iff_bijOn_of_mapsTo (mapsTo_iff_image_subset.mpr he.le)).mp he.ge

/-- Periodicity for any auxiliary operator propagates to the entire inverse tree. -/
theorem tree_subset_periodicPts (hl : CoprimeLift f g) (hc : Commute f g)
    (hfin : ∀ t, (f ⁻¹' {t}).Finite) (hy : y ∈ periodicPts g) :
    Tree f y ⊆ periodicPts g := by
  obtain ⟨m, hm, hmy⟩ := mem_periodicPts.mp hy
  rintro x ⟨n, hx⟩
  let S := f^[n] ⁻¹' {y}
  have : Finite S := finite_level hfin y n
  have hb := hl.bijOn_level hc hfin hmy n
  have hinj := hb.mapsTo.restrict_inj.mpr hb.injOn
  have hsem : Semiconj (Subtype.val : S → Y) (hb.mapsTo.restrict _ _ _) g^[m] := fun _ => rfl
  obtain ⟨k, hk, hper⟩ := mem_periodicPts.mp (hinj.mem_periodicPts ⟨x, hx⟩)
  refine mk_mem_periodicPts (Nat.mul_pos hm hk) ?_
  rw [IsPeriodicPt, iterate_mul]
  exact hper.map hsem

end CoprimeLift

variable [TopologicalSpace Y]

theorem dense_tree_image (hc : Commute f g) (hg : Continuous g) (hs : Surjective g)
    (hy : Dense (Tree f y)) : Dense (Tree f (g y)) :=
  hs.denseRange.dense_of_mapsTo hg hy (mapsTo_tree hc y)

/-- Pick a point over the good open while keeping the prescribed endpoint `x`.
The lift and its image reach their respective roots at the very same level. -/
theorem CoprimeLift.exists_lift_in_open (hl : CoprimeLift f h) (hx : h x = b)
    (hd : Dense (Tree f b)) {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (n : ℕ) (x' z' : Y), f^[n] x' = x ∧ h x' = z' ∧ z' ∈ U ∧ f^[n] z' = b := by
  obtain ⟨z', hz', n, hn⟩ := hd.inter_open_nonempty U hU hne
  obtain ⟨x', he, he'⟩ := hl.iterate_left n z' x (hn.trans hx.symm)
  exact ⟨n, x', z', he', he, hz', hn⟩

/-- `A` holds on the anchor tree and descends along `g` to `B`. Over the good
open, `B` pulls back along `h` to `S`; only forward stability of `S` is required.
In particular the auxiliary map `f` can be chosen separately for each `h`. -/
theorem propagate_from_anchor {A B S U : Set Y} (hc : Commute f g)
    (lg : CoprimeLift f g) (lh : CoprimeLift f h) (hz : g z = b) (hx : h x = b)
    (hd : Dense (Tree f b)) (hU : IsOpen U) (hne : U.Nonempty)
    (ha : Tree f z ⊆ A) (hg : MapsTo g A B) (hgood : ∀ t, h t ∈ U → h t ∈ B → t ∈ S)
    (hf : MapsTo f S S) : x ∈ S := by
  have hb : Tree f b ⊆ B := by
    rw [← hz, ← lg.image_tree hc]
    exact (image_mono ha).trans hg.image_subset
  obtain ⟨n, x', z', he, rfl, hu, hn⟩ := lh.exists_lift_in_open hx hd hU hne
  exact he ▸ hf.iterate n (hgood x' hu (hb ⟨n, hn⟩))

/-- A concrete germ criterion. The identity of the action on each source germ
implies identity on the target germ by injectivity of pullback. The inverse-fiber
implication `hgood` is required only over `U`, not at the original root. -/
theorem fixed_of_anchor_germs {γ : Y → Y} {R : Y → Type*} {U : Set Y}
    (hc : Commute f g) (lg : CoprimeLift f g) (lh : CoprimeLift f h)
    (hz : g z = b) (hx : h x = b) (hd : Dense (Tree f b)) (hU : IsOpen U)
    (hne : U.Nonempty) (hγ : Commute γ f) (σ : ∀ t, R t → R t)
    (pull : ∀ t, R (g t) → R t) (hinj : ∀ t, Injective (pull t))
    (hσ : ∀ t, Semiconj (pull t) (σ (g t)) (σ t))
    (ha : ∀ t ∈ Tree f z, σ t = id) (hgood : ∀ t, h t ∈ U → σ (h t) = id → γ t = t) :
    γ x = x := by
  refine propagate_from_anchor (A := {t | σ t = id}) (B := {t | σ t = id})
    (S := {t | γ t = t}) hc lg lh hz hx hd hU hne (fun t ht => ha t ht) ?_ hgood ?_
  · intro t ht
    change σ t = id at ht
    change σ (g t) = id
    funext a
    exact hinj t ((hσ t a).trans (congrFun ht _))
  · intro t ht
    exact (hγ t).trans (congrArg f (show γ t = t from ht))

/-- A point is exceptional if its inverse tree fails to be dense. -/
def Exceptional (f : Y → Y) : Set Y := {y | ¬ Dense (Tree f y)}

theorem preimage_exceptional_subset (hc : Commute f g) (hg : Continuous g)
    (hs : Surjective g) : g ⁻¹' Exceptional f ⊆ Exceptional f :=
  fun _ hy hd => hy (dense_tree_image hc hg hs hd)

/-- A simultaneous inverse basin for a family of operators. -/
def Basin {ι : Type*} (F : ι → Y → Y) (b : Y) : Set Y := {x | ∃ i, F i x = b}

/-- If the simultaneous basin is dense, a single operator already has dense
inverse tree as soon as its exceptional closure is proper. -/
theorem dense_tree_of_dense_basin {ι : Type*} {F : ι → Y → Y}
    (hc : ∀ i, Commute f (F i)) (hF : ∀ i, Continuous (F i)) (hs : ∀ i, Surjective (F i))
    (hd : Dense (Basin F b)) (hne : closure (Exceptional f) ≠ univ) : Dense (Tree f b) := by
  by_contra hb
  apply hne
  apply Dense.closure_eq
  apply hd.mono
  rintro t ⟨i, hi⟩
  apply preimage_exceptional_subset (hc i) (hF i) (hs i)
  exact show F i t ∈ Exceptional f from hi.symm ▸ (show b ∈ Exceptional f from hb)

variable [NoetherianSpace Y]

/-- A proper inclusion would pull back to another proper inclusion at every
step: continuity preserves closedness and surjectivity reflects equality. -/
theorem preimage_eq_of_isClosed (hf : Continuous f) (hs : Surjective f)
    {Z : Set Y} (hZ : IsClosed Z) (hsub : f ⁻¹' Z ⊆ Z) : f ⁻¹' Z = Z := by
  suffices ∀ T : Closeds Y, f ⁻¹' (T : Set Y) ⊆ T → f ⁻¹' (T : Set Y) = T from
    this ⟨Z, hZ⟩ hsub
  intro T
  apply wellFounded_lt.induction T
  intro S ih h
  by_contra hn
  let P : Closeds Y := ⟨f ⁻¹' (S : Set Y), S.isClosed.preimage hf⟩
  have hlt : P < S := lt_of_le_of_ne (show P ≤ S from h) fun he =>
    hn (congrArg (fun C : Closeds Y => (C : Set Y)) he)
  exact hn (hs.preimage_injective (ih P hlt (preimage_mono h)))

theorem preimage_closure_eq_of_preimage_subset (hf : Continuous f) (ho : IsOpenMap f)
    (hs : Surjective f) {S : Set Y} (h : f ⁻¹' S ⊆ S) : f ⁻¹' closure S = closure S :=
  preimage_eq_of_isClosed hf hs isClosed_closure
    (ho.preimage_closure_subset_closure_preimage.trans (closure_mono h))

/-- No periodicity hypothesis on the root is needed. -/
theorem preimage_closure_tree (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f)
    (y : Y) : f ⁻¹' closure (Tree f y) = closure (Tree f y) :=
  preimage_closure_eq_of_preimage_subset hf ho hs (preimage_tree_subset f y)

theorem image_closure_tree (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f)
    (y : Y) : f '' closure (Tree f y) = closure (Tree f y) :=
  (congrArg (Set.image f) (preimage_closure_tree hf ho hs y).symm).trans
    (image_preimage_eq _ hs)

/-- The same DCC argument works for an entire basin, one operator at a time. -/
theorem preimage_closure_basin {ι : Type*} {F : ι → Y → Y}
    (hc : ∀ i, ∃ j, F j = F i ∘ g) (hg : Continuous g) (ho : IsOpenMap g)
    (hs : Surjective g) (b : Y) : g ⁻¹' closure (Basin F b) = closure (Basin F b) := by
  apply preimage_closure_eq_of_preimage_subset hg ho hs
  rintro x ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hc i
  exact ⟨j, by rw [hj]; exact hi⟩

/-- Equivalently, the exceptional set is the union of all proper closed totally
invariant subsets. This does not assert that the union is itself closed. -/
theorem mem_exceptional_iff (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f) :
    y ∈ Exceptional f ↔ ∃ Z : Set Y, IsClosed Z ∧ Z ≠ univ ∧ f ⁻¹' Z = Z ∧ y ∈ Z := by
  constructor
  · intro hy
    exact ⟨closure (Tree f y), isClosed_closure, fun he => hy (dense_iff_closure_eq.mpr he),
      preimage_closure_tree hf ho hs y, subset_closure (root_mem_tree f y)⟩
  · rintro ⟨Z, hZ, hne, he, hy⟩ hd
    have hsub := closure_minimal (tree_subset_of_preimage_subset he.le hy) hZ
    rw [hd.closure_eq] at hsub
    exact hne (univ_subset_iff.mp hsub)

/-- Every commuting continuous open surjection preserves the exceptional closure
in both directions. No coprimality is needed for this assertion. -/
theorem preimage_closure_exceptional (hc : Commute f g) (hg : Continuous g)
    (ho : IsOpenMap g) (hs : Surjective g) :
    g ⁻¹' closure (Exceptional f) = closure (Exceptional f) :=
  preimage_closure_eq_of_preimage_subset hg ho hs (preimage_exceptional_subset hc hg hs)

theorem image_closure_exceptional (hc : Commute f g) (hg : Continuous g)
    (ho : IsOpenMap g) (hs : Surjective g) :
    g '' closure (Exceptional f) = closure (Exceptional f) :=
  (congrArg (Set.image g) (preimage_closure_exceptional hc hg ho hs).symm).trans
    (image_preimage_eq _ hs)

/-- A single closed branch/singular locus bounding *every* proper invariant
closed set also bounds the closure of their union. -/
theorem closure_exceptional_subset (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f)
    {D : Set Y} (hD : IsClosed D)
    (hbound : ∀ Z : Set Y, IsClosed Z → Z ≠ univ → f ⁻¹' Z = Z → Z ⊆ D) :
    closure (Exceptional f) ⊆ D := by
  apply closure_minimal _ hD
  intro y hy
  obtain ⟨Z, hZ, hne, he, hyZ⟩ := (mem_exceptional_iff hf ho hs).mp hy
  exact hbound Z hZ hne he hyZ

end TorsionFields.Rigidity.TowerLifting
