import Research.Geometry.TransientTreeAct
import Research.Geometry.ExceptionalNormalLocus
import Research.Geometry.UniformModelOpenBase
import Research.Geometry.Anchor

/-! A single inverse tree on a horizontal subvariety preserved by almost all
primes. One other returning prime controls the branches of all its iterates. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter TopologicalSpace
open VerticalBranch CoprimeLifting ExceptionalOrbit
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
  {x : Y.geometricFiber K} {v w : Place K}

private lemma fixed_prime_avoiding (hx : ∀ᶠ v : Place K in cofinite, Y.geometricEnd K (primeId v) x = x)
    {N : ℕ} (hN : 0 < N) :
    ∃ v : Place K, Y.geometricEnd K (primeId v) x = x ∧ (norm v).Coprime N := by
  let S := (eventually_cofinite.mp hx).toFinset
  have h : 0 < N * ∏ r ∈ S, norm r := Nat.mul_pos hN (Finset.prod_pos fun _ _ ↦ Nat.card_pos)
  obtain ⟨v, p, e, -, hc, he⟩ := exists_norm_power_avoiding K h
  have hv : (norm v).Coprime (N * ∏ r ∈ S, norm r) := by rw [he]; exact hc.pow_left e
  refine ⟨v, ?_, hv.of_dvd_right (dvd_mul_right _ _)⟩
  by_contra hn
  have hs : v ∈ S := (eventually_cofinite.mp hx).mem_toFinset.mpr hn
  have hc' := hv.of_dvd_right ((Finset.dvd_prod_of_mem norm hs).trans (dvd_mul_left _ N))
  have hl : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact hl.ne' (by simpa [Nat.Coprime] using hc')

private lemma normalReturn_iterate {a : Id K} (ha : Y.geometricEnd K a x = x) (n : ℕ) :
    ⇑(Y.normalReturn (Y.geometricEnd_pow_fixed ha n)) = (⇑(Y.normalReturn ha))^[n] := by
  rw [Y.normalReturn_pow ha]
  induction n with
  | zero => rw [pow_zero, End.one_def]; rfl
  | succ n ih =>
    funext z
    rw [pow_succ, End.mul_def, Scheme.Hom.comp_apply, Function.iterate_succ_apply, ← ih]

variable [IsProper Y.π]

/-- A common dense étale target open for every iterate of one returning prime.
The auxiliary prime need only return once and have coprime norm. -/
theorem normalReturn_etale_powers (hv : Y.geometricEnd K (primeId v) x = x)
    (hw : Y.geometricEnd K (primeId w) x = x) (hc : (norm v).Coprime (norm w)) :
    ∃ W : (Y.normalComponent x).Opens, Dense (W : Set (Y.normalComponent x)) ∧
      ∀ n : ℕ, Etale (Y.normalReturn (Y.geometricEnd_pow_fixed hv n) ∣_ W) := by
  let F (n : ℕ) := Y.normalReturn (Y.geometricEnd_pow_fixed hv n)
  have (n : ℕ) : IsFinite (F n) := Y.normalReturn_finite _
  have := Y.normalReturn_finite hw
  have hdeg (n : ℕ) : (degree (Y.normalReturn hw)).Coprime (degree (F n)) := by
    have he : degree (F n) = degree (End.of (Y.normalReturn hv) ^ n) := by
      congr 1
      exact Y.normalReturn_pow hv n _
    rw [he, degree_pow]
    exact (Y.normalReturn_prime_coprime hw hv hc.symm).pow_right n
  have h := finite_of_coprime_maps (Y.normalBase x) (normalVariety_integrallyClosed _)
    F (Y.normalReturn hw) (Y.normalReturn_prime_expands hw).2 hdeg (fun _ ↦ Y.normalReturn_comm hw _)
  obtain ⟨W, hd, -, -, he⟩ := exists_uniform_etale_open_of_finite_branch (Y.normalBase x)
    (normalVariety_integrallyClosed _) h (by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact hn.1)
  exact ⟨W, hd, fun n ↦ he (F n) (Set.subset_iUnion (fun m ↦ branch (F m)) n)⟩

/-- An isolated fixed fibre of any positive iterate would force a residue
degree equal to the full degree, impossible off the generic point. -/
theorem normalReturn_dense_inverse (hv : Y.geometricEnd K (primeId v) x = x)
    {W : (Y.normalComponent x).Opens}
    (he : ∀ n : ℕ, Etale (Y.normalReturn (Y.geometricEnd_pow_fixed hv n) ∣_ W))
    {y : Y.normalComponent x} (hy : y ∈ W) : Dense (inverseOrbit (Y.normalReturn hv) y) := by
  have : AlgebraicGeometry.IsNoetherian (Y.normalComponent x) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (Y.normalBase x)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (Y.normalBase x) }
  have := Y.normalReturn_finite hv
  let f := Y.normalReturn hv
  have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have ho := isOpenMap_of_finite_normal f (normalVariety_integrallyClosed _)
  refine dense_of_mem f.continuous f.surjective ho
    (fun _ _ h e ↦ (f.isDiscrete_preimage_singleton _).eq_of_specializes h e rfl) W.isOpen ?_ hy
  intro n hn z hz hs
  by_contra hne
  rw [← Y.normalReturn_iterate hv] at hs
  have hfix : Y.normalReturn (Y.geometricEnd_pow_fixed hv n) z = z := by
    change z ∈ Y.normalReturn (Y.geometricEnd_pow_fixed hv n) ⁻¹' {z}
    rw [hs]; exact Set.mem_singleton _
  exact Y.normalReturn_not_etale_of_singleton hn (Y.geometricEnd_pow_fixed hv n) z hfix hne hs hz
    (he n)

variable [Algebra K ℂ]

theorem normalActOf_dense_inverse (hv : Y.geometricEnd K (primeId v) x = x)
    {W : (Y.normalComponent x).Opens}
    (he : ∀ n : ℕ, Etale (Y.normalReturn (Y.geometricEnd_pow_fixed hv n) ∣_ W))
    (q : Y.NormalPoint x) (hq : q.val (closedPoint ℂ) ∈ W)
    (V : (Y.normalComponent x).Opens) (hV : Nonempty V) :
    ∃ (n : ℕ) (q' : Y.NormalPoint x), (Y.normalActOf hv)^[n] q' = q ∧
      q'.val (closedPoint ℂ) ∈ V := by
  have hd := Y.normalReturn_dense_inverse hv he hq
  obtain ⟨z, hz, hzV⟩ := hd.exists_mem_open V.isOpen (Set.nonempty_coe_sort.mp hV)
  obtain ⟨n, hn⟩ := mem_inverseOrbit.mp hz
  rw [← Y.normalReturn_iterate hv] at hn
  obtain ⟨q', hq', hz'⟩ := Y.exists_normalActOf_at (Y.geometricEnd_pow_fixed hv n) q z hn
  exact ⟨n, q', (Y.normalActOf_iterate hv n q').trans hq', hz'.symm ▸ hzV⟩

/-- One prime and one open work for every complex root supported on this
part of the subvariety. The subvariety need not be a component of the model. -/
theorem exists_transient_tree (x : Y.genericFiber)
    (hx : ∀ᶠ v : Place K in cofinite, Y.geometricEnd K (primeId v) x = x) :
    ∃ (v : Place K) (hv : Y.geometricEnd K (primeId v) x = x) (U : Y.genericFiber.Opens),
      x ∈ U ∧ ∀ P : Y.Pt ℂ, Y.supportPoint P ∈ U → Y.supportPoint P ∈ closure {x} →
        ∃ q : Y.NormalPoint x, Y.normalPush q = P ∧
          ∀ V : (Y.normalComponent x).Opens, Nonempty V →
            ∃ (n : ℕ) (q' : Y.NormalPoint x), (Y.normalActOf hv)^[n] q' = q ∧
              q'.val (closedPoint ℂ) ∈ V := by
  obtain ⟨v, hv, -⟩ := Y.fixed_prime_avoiding hx Nat.one_pos
  obtain ⟨w, hw, hc⟩ := Y.fixed_prime_avoiding hx (show 0 < norm v from Nat.card_pos)
  obtain ⟨W, hd, he⟩ := Y.normalReturn_etale_powers hv hw hc.symm
  have := Y.normalProjection_finite x
  let π := Y.normalProjection x
  let U : Y.genericFiber.Opens := ⟨(π '' (W : Set (Y.normalComponent x))ᶜ)ᶜ,
    (π.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨v, hv, U, ?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    have heq := (π.isDiscrete_preimage_singleton x).eq_of_specializes
      (genericPoint_specializes z) (Y.normalProjection_generic x) e
    obtain ⟨y, hy⟩ := hd.nonempty
    exact hz (heq ▸ (genericPoint_specializes y).mem_open W.isOpen hy)
  · intro P hP hPx
    obtain ⟨q, rfl⟩ := Y.exists_normalPoint P hPx
    refine ⟨q, rfl, Y.normalActOf_dense_inverse hv he q ?_⟩
    rw [supportPoint, Y.genericPoint_normalPush] at hP
    by_contra h
    exact hP ⟨q.val (closedPoint ℂ), h, rfl⟩

#print axioms normalReturn_etale_powers
#print axioms normalReturn_dense_inverse
#print axioms normalActOf_dense_inverse
#print axioms exists_transient_tree
end TorsionFields.Geometry.Model
