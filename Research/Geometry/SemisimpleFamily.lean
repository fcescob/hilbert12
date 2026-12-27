import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Simultaneous eigenvectors and the first nonscalar layer of a commuting family. -/
noncomputable section
namespace TorsionFields.Geometry.SemisimpleFamily
open Module Module.End Polynomial
open scoped Classical Matrix

section Joint
variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma semisimple_of_spanning {f : End K V} (h : ⨆ μ, f.eigenspace μ = ⊤) :
    f.IsSemisimple := by
  obtain ⟨p, m, hp, -, hd⟩ := exists_squarefree_dvd_pow_of_ne_zero (minpoly.ne_zero_of_finite K f)
  apply isSemisimple_of_squarefree_aeval_eq_zero hp
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← h]
  apply iSup_le
  intro μ x hx
  apply LinearMap.mem_ker.mpr
  rw [mem_eigenspace_iff] at hx
  have he := aeval_apply_of_mem_apply_eq_smul (p := p ^ m) hx
  rw [minpoly.dvd_iff.mp hd, LinearMap.zero_apply, eval_pow] at he
  rw [aeval_apply_of_mem_apply_eq_smul hx]
  rcases smul_eq_zero.mp he.symm with hμ | rfl
  · rw [eq_zero_of_pow_eq_zero hμ, zero_smul]
  · exact smul_zero _

variable (f : ι → End K V) (hc : ∀ i j, Commute (f i) (f j))

private lemma joint_span [IsAlgClosed K] (hc : ∀ i j, Commute (f i) (f j)) :
    ⨆ χ : ι → K, ⨅ i, (f i).maxGenEigenspace (χ i) = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun i j _ => hc i j) (fun i => (f i).iSup_maxGenEigenspace_eq_top)

include hc in
/-- The basis can be indexed just like any previously chosen basis, even for an
infinite family of operators. -/
theorem eigenbasis_of_isAlgClosed [IsAlgClosed K] {J : Type*} (b : Basis J K V)
    (hs : ∀ i, (f i).IsSemisimple) :
    ∃ B : Basis J K V, ∀ j, ∃ χ : ι → K, ∀ i, f i (B j) = χ i • B j := by
  let P (χ : ι → K) := ⨅ i, (f i).maxGenEigenspace (χ i)
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent K (⋃ χ, (P χ : Set V))
  rw [Submodule.span_iUnion] at hspan
  simp_rw [Submodule.span_eq] at hspan
  have htop : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : s → V)) := by
    rw [Subtype.range_coe, hspan]
    exact (joint_span f hc).ge
  let b' := Basis.mk hli htop
  refine ⟨b'.reindex (b'.indexEquiv b), fun j => ?_⟩
  rw [Basis.reindex_apply]
  let x := (b'.indexEquiv b).symm j
  have hxval : b' x = x.val := by unfold b'; rw [Basis.mk_apply]
  rw [hxval]
  obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp (hsub x.property)
  refine ⟨χ, fun i => ?_⟩
  have hx := (Submodule.mem_iInf _).mp (show x.val ∈ P χ from hχ) i
  rw [(hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, mem_eigenspace_iff] at hx
  exact hx

/-- Shrink an invariant subspace on which some `N i` acts nontrivially until
all double products vanish. No finite generating set for `N` is needed. -/
private lemma second_layer (N : ι → End K V) (hN : ∀ i j, Commute (N i) (N j))
    (P : Submodule K V) (hp : ∀ i, Set.MapsTo (N i) P P)
    (hn : ∀ x ∈ P, ∀ i, ∃ k : ℕ, (N i ^ k) x = 0)
    (hw : ∃ w ∈ P, ∃ i, N i w ≠ 0) :
    ∃ w : V, (∃ i, N i w ≠ 0) ∧ ∀ i j, N i (N j w) = 0 := by
  suffices ∀ d : ℕ, ∀ Q : Submodule K V, finrank K Q = d → Q ≤ P →
      (∀ i, Set.MapsTo (N i) Q Q) → (∃ w ∈ Q, ∃ i, N i w ≠ 0) →
      ∃ w : V, (∃ i, N i w ≠ 0) ∧ ∀ i j, N i (N j w) = 0 from
    this _ P rfl le_rfl hp hw
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rintro Q hdim hQ hstab ⟨w, hwQ, i₀, hi₀⟩
    by_cases h : ∀ i j, N i (N j w) = 0
    · exact ⟨w, ⟨i₀, hi₀⟩, h⟩
    push Not at h
    obtain ⟨i, j, hij⟩ := h
    let R := Q.map (N j)
    have hle : R ≤ Q := by
      rintro _ ⟨x, hx, rfl⟩
      exact hstab j hx
    have hlt : R < Q := by
      refine lt_of_le_not_ge hle fun hge => ?_
      have hinj := (LinearMap.injOn_iff_surjOn (p := Q) (f := N j)
        (fun _ hx => hstab j hx)).mpr (fun _ hx => hge hx)
      obtain ⟨m, hm⟩ := hn w (hQ hwQ) j
      have he : Set.InjOn (N j ^ m) Q := by
        rw [Module.End.coe_pow]
        exact hinj.iterate (hstab j) m
      have hw0 := he hwQ Q.zero_mem (hm.trans (map_zero _).symm)
      exact hi₀ (by rw [hw0, map_zero])
    refine ih _ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hdim) R rfl
      (hle.trans hQ) ?_ ⟨N j w, Submodule.mem_map_of_mem hwQ, i, hij⟩
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨N k x, hstab k hx, LinearMap.congr_fun (hN j k).eq x⟩

include hc in
/-- On a nonscalar joint block there is a vector not in the common eigenkernel
whose image under every shifted operator belongs to that kernel. The different
images need not be collinear. -/
theorem second_kernel_of_isAlgClosed [IsAlgClosed K] (hs : ∃ i, ¬ (f i).IsSemisimple) :
    ∃ (χ : ι → K) (w : V), (∃ j, f j w - χ j • w ≠ 0) ∧
      ∀ i j, f i (f j w - χ j • w) = χ i • (f j w - χ j • w) := by
  let P (χ : ι → K) := ⨅ i, (f i).maxGenEigenspace (χ i)
  have hex : ∃ χ : ι → K, ∃ w ∈ P χ, ∃ i, f i w ≠ χ i • w := by
    by_contra! h
    obtain ⟨i, hi⟩ := hs
    apply hi
    apply semisimple_of_spanning
    rw [eq_top_iff, ← joint_span f hc]
    exact iSup_le fun χ x hx => Submodule.mem_iSup_of_mem (χ i)
      (mem_eigenspace_iff.mpr (h χ x hx i))
  obtain ⟨χ, w, hw, j, hj⟩ := hex
  let N (i : ι) := f i - χ i • (1 : End K V)
  have hN (i k) : Commute (N i) (N k) := by
    simp only [N, ← Algebra.algebraMap_eq_smul_one]
    exact ((hc i k).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
      (Algebra.commute_algebraMap_left _ _)
  have hstable (i) : Set.MapsTo (N i) (P χ) (P χ) := by
    intro x hx
    refine (P χ).sub_mem ?_ ((P χ).smul_mem (χ i) hx)
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    exact mapsTo_maxGenEigenspace_of_comm (hc k i) (χ k) ((Submodule.mem_iInf _).mp hx k)
  obtain ⟨u, hu, he⟩ := second_layer N hN (P χ) hstable
    (fun x hx => (mem_iInf_maxGenEigenspace_iff f χ x).mp hx)
    ⟨w, hw, j, sub_ne_zero.mpr hj⟩
  exact ⟨χ, u, hu, fun i k => sub_eq_zero.mp (he i k)⟩

end Joint

section ScalarExtension
variable {D : Type*} [Field D] (E : Type*) [Field E] [Algebra D E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise extension of a square matrix, acting on column vectors. -/
def extend : Matrix n n D →ₐ[D] End E (n → E) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars D).comp (Algebra.ofId D E).mapMatrix

lemma extend_apply (M : Matrix n n D) (v : n → E) :
    extend E M v = M.map (algebraMap D E) *ᵥ v := rfl

lemma extend_injective : Function.Injective (extend (D := D) (n := n) E) := by
  intro M N h
  have he : M.map (algebraMap D E) = N.map (algebraMap D E) :=
    Matrix.toLinAlgEquiv'.injective h
  exact Matrix.ext fun i j => (algebraMap D E).injective (congrArg (fun A => A i j) he)

private lemma extend_aeval_eq_zero (M : Matrix n n D) (p : D[X]) :
    aeval (extend E M) (p.map (algebraMap D E)) = 0 ↔ aeval (Matrix.toLin' M) p = 0 := by
  rw [aeval_map_algebraMap, aeval_algHom_apply, map_eq_zero_iff _ (extend_injective E),
    ← minpoly.dvd_iff, ← minpoly.dvd_iff, Matrix.minpoly_toLin']

/-- Over perfect fields, semisimplicity is unchanged by entrywise extension.
For descent, a squarefree divisor of the original minimal polynomial whose
power kills the matrix already kills it after extension, hence before it. -/
theorem isSemisimple_extend_iff [PerfectField D] (M : Matrix n n D) :
    (extend E M).IsSemisimple ↔ IsSemisimple (Matrix.toLin' M) := by
  constructor
  · intro h
    obtain ⟨p, m, hp, -, hd⟩ := exists_squarefree_dvd_pow_of_ne_zero
      (minpoly.ne_zero_of_finite D (Matrix.toLin' M))
    apply isSemisimple_of_squarefree_aeval_eq_zero hp
    rw [← extend_aeval_eq_zero E, ← minpoly.dvd_iff]
    apply h.minpoly_squarefree.isRadical m
    rw [← Polynomial.map_pow, minpoly.dvd_iff, extend_aeval_eq_zero]
    exact minpoly.dvd_iff.mp hd
  · intro h
    apply isSemisimple_of_squarefree_aeval_eq_zero
      ((PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree).map
        (f := algebraMap D E)).squarefree
    exact (extend_aeval_eq_zero E M _).mpr (minpoly.aeval _ _)

end ScalarExtension
end TorsionFields.Geometry.SemisimpleFamily

#print axioms TorsionFields.Geometry.SemisimpleFamily.isSemisimple_extend_iff
#print axioms TorsionFields.Geometry.SemisimpleFamily.second_kernel_of_isAlgClosed
