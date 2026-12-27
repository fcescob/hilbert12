import Research.Geometry.RankGeneratorsPowers
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Module

/-! Generators chosen inside an arbitrary subgroup of a product of principal
units. Neither density in the ambient product nor a topology on the source
is assumed. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

open Module Multiplicative
open scoped Classical

variable {p k m : ℕ} [Fact p.Prime] {A : Type*}

/-- Nakayama gives a basis of the integral span consisting of elements of the
original family. Fill any unused positions by the identity of the source. -/
private lemma select_span [One A] (v : A → Fin k → ℤ_[p])
    (hr : finrank ℤ_[p] (Submodule.span ℤ_[p] (Set.range v)) ≤ m) :
    ∃ x : Fin m → A, Submodule.span ℤ_[p] (Set.range v) ≤
      Submodule.span ℤ_[p] (Set.range (v ∘ x)) := by
  let S := Submodule.span ℤ_[p] (Set.range v)
  let w : A → S := fun a => ⟨v a, Submodule.subset_span (Set.mem_range_self a)⟩
  have hw : Submodule.span ℤ_[p] (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    rfl
  have : FinitePresentation ℤ_[p] S := finitePresentation_of_finite _ _
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat w hw
  have : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ Fintype.card (Fin m) := by
    rw [← finrank_eq_card_basis b, Fintype.card_fin]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let x := Function.extend e a (fun _ => 1)
  refine ⟨x, ?_⟩
  calc
    S = Submodule.span ℤ_[p] (S.subtype '' Set.range b) := by
      rw [← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
    _ ≤ _ := by
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e i, by rw [Function.comp_apply, show x (e i) = a i from
        e.injective.extend_apply _ _ _, hb]; rfl⟩

/-- The product of the Smith coefficients clears all denominators. Its unit
factor can be discarded, leaving a nonzero natural power of `p`. -/
private lemma full_rank_power (S : Submodule ℤ_[p] (Fin k → ℤ_[p]))
    (hr : finrank ℤ_[p] S = finrank ℤ_[p] (Fin k → ℤ_[p])) :
    ∃ M : ℕ, 0 < M ∧ ∀ z : Fin k → ℤ_[p], (M : ℤ_[p]) • z ∈ S := by
  let b := Pi.basisFun ℤ_[p] (Fin k)
  let B := Submodule.smithNormalFormTopBasis b hr
  let c := Submodule.smithNormalFormCoeffs b hr
  let P := ∏ i, c i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Submodule.smithNormalFormCoeffs_ne_zero b hr i
  have hd : P ∣ (p : ℤ_[p]) ^ P.valuation :=
    (PadicInt.unitCoeff hP).isUnit.dvd_mul_left.mp (dvd_of_eq (PadicInt.unitCoeff_spec hP))
  refine ⟨p ^ P.valuation, pow_pos (Fact.out : p.Prime).pos _, fun z => ?_⟩
  rw [Nat.cast_pow, ← B.sum_repr z, Finset.smul_sum]
  apply S.sum_mem
  intro i _
  have hi : c i • B i ∈ S := by
    rw [show c i • B i = _ from (Submodule.smithNormalFormBotBasis_def b hr i).symm]
    exact Subtype.property _
  obtain ⟨t, ht⟩ := (Finset.dvd_prod_of_mem c (Finset.mem_univ i)).trans hd
  rw [smul_comm, ht, mul_comm, mul_smul]
  exact S.smul_mem _ (S.smul_mem _ hi)

private def powersEquiv (hp : 2 < p) :
    Multiplicative (Fin k → ℤ_[p]) ≃* (Fin k → U p) :=
  (MulEquiv.piMultiplicative (fun _ : Fin k => ℤ_[p])).trans
    (MulEquiv.piCongrRight fun _ => (principalEquiv hp).toMulEquiv)

private def coordinates (hp : 2 < p) (z : Fin k → U p) : Fin k → ℤ_[p] :=
  ((powersEquiv hp).symm z).toAdd

private lemma mem_closure_of_span (hp : 2 < p) (v : Fin m → Fin k → U p) (z : Fin k → U p)
    (hz : coordinates hp z ∈ Submodule.span ℤ_[p] (Set.range (coordinates hp ∘ v))) :
    z ∈ closure (Set.range fun u : Fin m → ℕ => ∏ i, v i ^ u i) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz
  let F := fun r : Fin m → ℤ_[p] => powersEquiv hp (ofAdd (∑ i, r i • coordinates hp (v i)))
  have hcont : Continuous (powersEquiv (k := k) hp) := continuous_pi fun i =>
    (principalEquiv hp).continuous_toFun.comp (continuous_ofAdd.comp
      ((continuous_apply i).comp continuous_toAdd))
  have hF : Continuous F := hcont.comp (continuous_ofAdd.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const))
  have he : F c = z := by
    change powersEquiv hp (ofAdd (∑ i, c i • (coordinates hp ∘ v) i)) = z
    rw [hc]
    exact (powersEquiv hp).apply_symm_apply _
  have hd : DenseRange (fun u : Fin m → ℕ => fun i => (u i : ℤ_[p])) :=
    DenseRange.piMap (fun _ : Fin m => PadicInt.denseRange_natCast (p := p))
  rw [← he]
  refine hd.induction_on c (isClosed_closure.preimage hF) ?_
  intro u
  apply subset_closure
  refine ⟨u, ?_⟩
  unfold F
  rw [ofAdd_sum, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
  exact congrArg (· ^ u i) ((powersEquiv hp).apply_symm_apply (v i)).symm

variable [CommGroup A]

private lemma relative_span (hp : 2 < p) (d : A →* (Fin k → U p))
    (hr : finrank ℤ_[p] (Submodule.span ℤ_[p] (Set.range (coordinates hp ∘ d))) ≤ m) :
    ∃ x : Fin m → A, ∀ z, coordinates hp z ∈
      Submodule.span ℤ_[p] (Set.range (coordinates hp ∘ d)) →
        z ∈ closure (Set.range fun u : Fin m → ℕ => ∏ i, d (x i) ^ u i) := by
  obtain ⟨x, hx⟩ := select_span (coordinates hp ∘ d) hr
  exact ⟨x, fun z hz => mem_closure_of_span hp (d ∘ x) z (hx hz)⟩

private lemma coordinates_rank_le (S : Submodule ℤ_[p] (Fin k → ℤ_[p])) : finrank ℤ_[p] S ≤ k := by
  simpa only [finrank_pi, Fintype.card_fin] using S.finrank_le

/-- `k` elements of the source suffice to generate its image topologically. -/
theorem relative_generators (hp : 2 < p) (d : A →* (Fin k → U p)) :
    ∃ x : Fin k → A, ∀ a, d a ∈ closure (Set.range fun u : Fin k → ℕ => ∏ i, d (x i) ^ u i) := by
  obtain ⟨x, hx⟩ := relative_span hp d (coordinates_rank_le _)
  exact ⟨x, fun a => hx (d a) (Submodule.subset_span ⟨a, rfl⟩)⟩

/-- Either one fewer generator suffices or the image closure contains all
powers of one fixed positive exponent. -/
theorem relative_generators_or_power (hp : 2 < p) (hk : 0 < k) (d : A →* (Fin k → U p)) :
    (∃ x : Fin (k - 1) → A, ∀ a, d a ∈
      closure (Set.range fun u : Fin (k - 1) → ℕ => ∏ i, d (x i) ^ u i)) ∨
    ∃ M : ℕ, 0 < M ∧ ∀ z : Fin k → U p, z ^ M ∈ closure (Set.range d) := by
  let S := Submodule.span ℤ_[p] (Set.range (coordinates hp ∘ d))
  have hle := coordinates_rank_le S
  by_cases hr : finrank ℤ_[p] S ≤ k - 1
  · obtain ⟨x, hx⟩ := relative_span hp d hr
    exact .inl ⟨x, fun a => hx (d a) (Submodule.subset_span ⟨a, rfl⟩)⟩
  right
  have he : finrank ℤ_[p] S = finrank ℤ_[p] (Fin k → ℤ_[p]) := by
    rw [finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨M, hM, hpow⟩ := full_rank_power S he
  obtain ⟨x, hx⟩ := relative_span hp d hle
  refine ⟨M, hM, fun z => ?_⟩
  have hz : coordinates hp (z ^ M) ∈ S := by
    unfold coordinates
    rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact hpow _
  refine closure_mono ?_ (hx _ hz)
  rintro _ ⟨u, rfl⟩
  exact ⟨∏ i, x i ^ u i, by rw [map_prod]; simp only [map_pow]⟩

/-- The form of the dichotomy used with the determinant rank test. -/
theorem relative_dichotomy (hp : 2 < p) (hk : 0 < k) (d : A →* (Fin k → U p)) :
    (∃ g : Fin (k - 1) → Fin k → ℤ_[p], Principal g ∧
      ∀ a, (fun j => (d a j).val.val) ∈ generated g) ∨
    ∃ M : ℕ, 0 < M ∧ ∀ z : Fin k → U p, z ^ M ∈ closure (Set.range d) := by
  refine (relative_generators_or_power hp hk d).imp_left ?_
  rintro ⟨x, hx⟩
  let v : U p →* ℤ_[p] := (Units.coeHom _).comp (U p).subtype
  let V := fun z : Fin k → U p => fun j => v (z j)
  have hV : Continuous V := continuous_pi fun j => U.continuous_val.comp (continuous_apply j)
  refine ⟨fun i => V (d (x i)), fun _ _ => U.principal _, fun a => ?_⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hV ⟨d a, hx a, rfl⟩)
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨u, ?_⟩
  funext j
  change (∏ i, v (d (x i) j) ^ u i) = v ((∏ i, d (x i) ^ u i) j)
  simp only [Finset.prod_apply, Pi.pow_apply, map_prod, map_pow]

#print axioms relative_generators
#print axioms relative_generators_or_power
#print axioms relative_dichotomy
end TorsionFields.Geometry.RankTest
