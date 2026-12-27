import Research.GcdMarks
import Research.Distribution
import Research.Type

/-! Simultaneous squarefree arguments. Ordinary divisibility detects subfields;
the gcd is a field intersection and computes a normalized trace. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical IsMulCommutative Topology
open Finset IntermediateField Module
namespace Code

variable (C : Code) (n : Finset ℕ → ℕ) (hmark : ∀ S, C.Mark S 1 (n S))
  (hgcd : ∀ S T, (n S).gcd (n T) = n (S ∩ T))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K} (hx : Good x)
  (L M : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]
  [FiniteDimensional K M] [IsAbelianGalois K M]

include hmark in
theorem mark_injective : Function.Injective n := by
  intro S T he
  ext i
  have h (U : Finset ℕ) : C.Hit (n U) i 1 ↔ i ∈ U := by
    rw [C.mark_hit (hmark U), Pi.one_apply, and_iff_left rfl]
  rw [← h S, ← h T, he]

include hgcd hmark in
theorem mark_dvd (S T : Finset ℕ) : n S ∣ n T ↔ S ⊆ T := by
  rw [← Nat.gcd_eq_left_iff_dvd, hgcd, (C.mark_injective n hmark).eq_iff, inter_eq_left]

include hmark in
theorem identity_sample : C.wave (algebraMap K ℂ x) (n (C.support hx L)) = C.value hx L 1 := by
  rw [C.wave_mark _ (hmark _),C.value_one]

omit [NumberField K] [FiniteDimensional K L] in
private lemma restrict_id : (1 : Gal(ℂ/K)).restrictNormal L = 1 :=
  map_one (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K))

end Code

variable {K : Type} [Field K] [Algebra K ℂ]
local instance meetFinite (L M : IntermediateField K ℂ) [FiniteDimensional K L] :
    FiniteDimensional K ↥(L ⊓ M) :=
  FiniteDimensional.of_injective (inclusion (inf_le_left : L ⊓ M ≤ L)).toLinearMap
    (inclusion (inf_le_left : L ⊓ M ≤ L)).injective
local instance meetAbelian (L M : IntermediateField K ℂ) [IsAbelianGalois K L] :
    IsAbelianGalois K ↥(L ⊓ M) :=
  IsAbelianGalois.of_algHom (inclusion (inf_le_left : L ⊓ M ≤ L))

/-- The arithmetic statement, with no custom definitions in its type. The
projection multiplier works on *any* finite list; its target need not even
be a number field. The `gcd` equation is an equality of integers, not merely
an equality of values obtained at two different arguments. -/
theorem integer_lattice :
    ∃ Y : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => Y z.1 z.2) {z | ‖z.1‖ < 1} ∧
      (∀ X : ℂ, ‖X‖ < 1 → ∀ t : ℂ, ‖Y X t‖ ≤ 3 * Real.exp (Real.pi * |t.im|)) ∧
      (∀ X : ℂ, ‖X‖ < 1 → ∀ B : ℝ,
        (∃ A : ℝ, ∀ t : ℂ, ‖Y X t‖ ≤ A * Real.exp (B * |t.im|)) ↔ Real.pi ≤ B) ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], ∃ x : K,
        ℚ⟮x⟯ = ⊤ ∧ ‖algebraMap K ℂ x‖ < 1 ∧
        let y : ℕ → ℂ := fun n => Y (algebraMap K ℂ x) n
        let P : IntermediateField K ℂ → ℂ → ℂ := fun M z =>
          ((Algebra.trace M M⟮z⟯ (AdjoinSimple.gen M z) / (finrank M M⟮z⟯ : M) : M) : ℂ)
        (∀ n, FiniteDimensional K K⟮y n⟯ ∧ IsAbelianGalois K K⟮y n⟯) ∧
        (∀ (M : IntermediateField K ℂ) (σ : Gal(ℂ/K)) (s : Finset ℕ),
          ∃ b : ℕ, 0 < b ∧ ∀ n ∈ s, y (b*n) = σ (P M (y n))) ∧
        (∀ B : ℂ → Prop, ∃ d : ℝ, (0 < d ↔ ∃ n, B (y n)) ∧ ∀ σ : Gal(ℂ/K),
          Filter.Tendsto (fun r : ℕ =>
            (((Ioc 0 r).filter (fun n => B (σ (y n)))).card : ℝ) / r)
            Filter.atTop (𝓝 d)) ∧
        ∃ N : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L], ℕ,
          ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
            0 < N L ∧ Squarefree (N L) ∧ K⟮y (N L)⟯ = L ∧
            (∃ z : L, (z : ℂ) = y (N L) ∧
              ∀ E : IntermediateField K L, ∃ b : Basis (Gal(L/E)) E L, ∀ h, b h = h z) ∧
            ∀ (M : IntermediateField K ℂ) [FiniteDimensional K M] [IsAbelianGalois K M],
              (N L ∣ N M ↔ L ≤ M) ∧ (N L).gcd (N M) = N (L ⊓ M) ∧
              P M (y (N L)) = y ((N L).gcd (N M)) := by
  obtain ⟨D⟩ := codes_exist
  obtain ⟨C,_,_,hp⟩ := D.sparse_codes
  obtain ⟨n,hn,hg,hs⟩ := C.gcd_marks
  refine ⟨C.wave,C.wave_analytic,fun _ => C.wave_bound,fun _ => C.wave_type_iff,
    fun K _ _ _ => ?_⟩
  obtain ⟨x,hx⟩ := exists_good K
  refine ⟨x,hx.1,hx.2.1,C.samples_abelian hx.2.1,C.simultaneous_trace hx.2.1,
    C.distribution hp hx.2.1,
    fun L _ _ => n (C.support hx L),fun L _ _ => ?_⟩
  dsimp only
  rw [C.identity_sample n hn hx L]
  refine ⟨(hn _).1,hs _,C.exactField hx L 1,⟨⟨_,C.value_mem hx L 1⟩,rfl,C.normal hx L⟩,
    fun M _ _ => ?_⟩
  have he : (n (C.support hx L)).gcd (n (C.support hx M)) = n (C.support hx (L ⊓ M)) := by
    rw [hg,C.support_inter]
  refine ⟨(C.mark_dvd n hn hg _ _).trans (C.support_le_iff hx M L),he,?_⟩
  rw [he,C.identity_sample n hn hx (L ⊓ M)]
  have ht := C.trace_intersection hx L M 1
  rw [Code.restrict_id L,Code.restrict_id (L ⊓ M)] at ht
  exact ht

#print axioms integer_lattice
end TorsionFields.RayWave
