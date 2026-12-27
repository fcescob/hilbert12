import Research.Geometry.NormalAnchor

/-! Simultaneous avoidance of bad loci on whole finite fibers. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  [IsProper Y.π]

/-- For each test `i`, require the entire `d i`-fiber, after applying `c i`,
to land in `U i`. The bad images are closed and miss the generic point. -/
theorem exists_normal_open_for_fibers {ι : Type*} [Finite ι] (d c : ι → Id K)
    (U : ι → (Y.normalComponent x).Opens) (hU : ∀ i, Nonempty (U i))
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ W : (Y.normalComponent x).Opens, Nonempty W ∧ W ≤ V ∧
      ∀ (i : ι) (p : Y.NormalPoint x), (Y.normalAct fix (d i) p).val (closedPoint ℂ) ∈ W →
        (Y.normalAct fix (c i) p).val (closedPoint ℂ) ∈ U i := by
  let X := Y.normalComponent x
  let f := Y.poweredMap fix
  let good (i : ι) : Set X := (f (d i) '' (f (c i) ⁻¹' (U i : Set X))ᶜ)ᶜ
  have ho : IsOpen (⋂ i, good i) := isOpen_iInter_of_finite fun i =>
    ((f (d i)).isClosedMap _ (((U i).isOpen.preimage (f (c i)).continuous).isClosed_compl)).isOpen_compl
  have mem (A : X.Opens) (hA : Nonempty A) : _root_.genericPoint X ∈ A :=
    ((genericPoint_spec X).mem_open_set_iff A.isOpen).mpr (by simpa using hA)
  have he (i : ι) : _root_.genericPoint X ∈ good i := by
    rintro ⟨p, hp, e⟩
    have ep : _root_.genericPoint X = p :=
      ((f (d i)).isDiscrete_preimage_singleton (_root_.genericPoint X)).eq_of_specializes
        ((genericPoint_spec X).specializes trivial) (map_generic (f (d i))) e
    apply hp
    change f (c i) p ∈ U i
    rw [← ep, map_generic]
    exact mem _ (hU i)
  let W : X.Opens := ⟨⋂ i, good i, ho⟩
  refine ⟨V ⊓ W, ⟨_, mem V inferInstance, Set.mem_iInter.mpr he⟩, inf_le_left, ?_⟩
  intro i p hp
  by_contra hn
  exact Set.mem_iInter.mp hp.2 i ⟨p.val (closedPoint ℂ), hn, rfl⟩

/-- The good open can be imposed on both whole fibers and their prescribed
transforms. In particular any subsequent return fixing `b'` preserves the
fiber over `b'`, and no new choice of the auxiliary prime is necessary. -/
theorem exists_normal_anchor_square_good (hm : 0 < m) {b z q : Y.NormalPoint x}
    (hd : Y.DensePrimeTrees fix b) {g h : Id K}
    (hg : Y.normalAct fix g z = b) (hh : Y.normalAct fix h q = b)
    {S : Finset (Place K)} (hz : Y.NormalReturns fix S z)
    (V U : (Y.normalComponent x).Opens) [Nonempty V] [Nonempty U] (C : Finset (Id K)) :
    ∃ (k : Id K) (b' z' q' : Y.NormalPoint x), b'.val (closedPoint ℂ) ∈ V ∧
      Y.normalAct fix k b' = b ∧ Y.normalAct fix k z' = z ∧ Y.normalAct fix k q' = q ∧
      Y.normalAct fix g z' = b' ∧ Y.normalAct fix h q' = b' ∧
      Y.NormalReturns fix S z' ∧ Y.NormalReturns fix S b' ∧
      ∀ t : Y.NormalPoint x, t = b' ∨ Y.normalAct fix g t = b' ∨ Y.normalAct fix h t = b' →
        t.val (closedPoint ℂ) ∈ U ∧ ∀ c ∈ C, (Y.normalAct fix c t).val (closedPoint ℂ) ∈ U := by
  let D : Finset (Id K) := {1, g, h}
  let E := insert 1 C
  obtain ⟨W, hW, hWV, hw⟩ := Y.exists_normal_open_for_fibers fix
    (fun i : D × E => i.1.val) (fun i => i.2.val) (fun _ => U) (fun _ => inferInstance) V
  obtain ⟨k,b',z',q',hb',hk,hkz,hkq,hg',hh',hz',hr⟩ :=
    Y.exists_normal_anchor_square fix hm hd hg hh hz W
  refine ⟨k,b',z',q',hWV hb',hk,hkz,hkq,hg',hh',hz',hr,fun t ht => ?_⟩
  have hd' : ∃ d ∈ D, Y.normalAct fix d t = b' := by
    rcases ht with e | e | e
    · exact ⟨1, by simp [D], (Y.normalAct_one fix t).trans e⟩
    · exact ⟨g, by simp [D], e⟩
    · exact ⟨h, by simp [D], e⟩
  obtain ⟨d,hD,ed⟩ := hd'
  have hmem (c : Id K) (hc : c ∈ E) : (Y.normalAct fix c t).val (closedPoint ℂ) ∈ U := by
    apply hw (⟨d,hD⟩, ⟨c,hc⟩) t
    change (Y.normalAct fix d t).val (closedPoint ℂ) ∈ W
    rwa [ed]
  exact ⟨by simpa using hmem 1 (Finset.mem_insert_self _ _),
    fun c hc => hmem c (Finset.mem_insert_of_mem hc)⟩

#print axioms exists_normal_open_for_fibers
#print axioms exists_normal_anchor_square_good
end TorsionFields.Geometry.Model
