import Research.Ground
import Research.TraceSystem
import Research.Samples

/-! Simultaneous exact generation, multiplicative reciprocity and an inverse
system under normalized traces. The final theorem uses only mathlib notions. -/
noncomputable section
namespace TorsionFields.RayWave
open IntermediateField Module Finset Hilbert12
open scoped Classical IsMulCommutative TorsionFields.Ray

namespace Code
variable (C : Code) {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : Good x) (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The selected support has exactly the degree of the field. -/
theorem support_card : (C.support hx L).card = finrank K L := by
  let e : (Gal(L/K) →* ℂ) ≃ AddChar (Additive Gal(L/K)) ℂ :=
    (AddChar.toMonoidHomEquiv (A := Additive Gal(L/K)) (M := ℂ)).symm
  let : Fintype (Gal(L/K) →* ℂ) := Fintype.ofEquiv _ e.symm
  have he : C.support hx L = univ.image (C.index hx L) := by
    ext i; simp [mem_support]
  rw [he,card_image_of_injective _ (C.index_injective hx L),card_univ,
    Fintype.card_congr e,AddChar.card_eq,Fintype.card_additive,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

/-- Any representatives of the required congruences work. -/
def argument (g : Gal(L/K)) : ℕ :=
  (C.mark_exists (C.support hx L) (C.phases hx L g)).choose

lemma argument_spec (g : Gal(L/K)) :
    C.Mark (C.support hx L) (C.phases hx L g) (C.argument hx L g) :=
  (C.mark_exists _ _).choose_spec

lemma at_argument (g : Gal(L/K)) :
    C.wave (algebraMap K ℂ x) (C.argument hx L g) = C.value hx L g :=
  C.wave_eq hx L (C.argument_spec hx L g)

include hx in
theorem generated : adjoin K (Set.range fun n : ℕ => C.wave (algebraMap K ℂ x) n) = KAb K := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨hfd,hgal⟩ := C.samples_abelian hx.2.1 n
    exact abelian_le_KAb _ (mem_adjoin_simple_self K _)
  · intro y hy
    obtain ⟨E,hfd,hgal,hy⟩ := mem_KAb.mp hy
    rw [← C.exactField hx E 1] at hy
    have hm : C.value hx E 1 ∈ Set.range (fun n : ℕ => C.wave (algebraMap K ℂ x) n) :=
      ⟨C.argument hx E 1,C.at_argument hx E 1⟩
    exact adjoin.mono K _ _ (Set.singleton_subset_iff.mpr hm) hy

variable {A : Budget.Data x} {m : Modulus K} {G : Type} [Group G] [Fintype G]
  (q : RayClass m →* G) (hq : Function.Surjective q) (p : C.GroundPlans A m (Nat.card G))

/-- A single base mark and a multiplier for each quotient element. The action
uses multiplication on *all* arguments of each class, not a lookup table of
values. All special values and conjugates are raw samples of the same wave. -/
theorem groundReciprocity :
    let t := C.groundSupport q hq p hx
    let a := C.groundPhases q hq p hx
    let Y : ℕ → ℂ := fun n => C.wave (algebraMap K ℂ x) n
    t.card = Nat.card G ∧ ∃ (n : G → ℕ) (b : G → ℕ),
      (∀ g, C.Mark t (a g) (n g)) ∧ (∀ g, C.Multiplier t (a g) (b g)) ∧
      Ray.Output q hq (Y (n 1)) (Y ∘ n) ∧
      (∃ z : Ray.target q, (z : ℂ) = Y (n 1) ∧ CompletelyNormal (Ray.target q) z) ∧
      (∀ u g r, C.Mark t (a g) r → C.Mark t (a (u*g)) (b u * r) ∧
        Y (b u * r) = Y (n (u*g))) ∧
      ∀ (I : PrimeTo m) g, Y (b (q (idealClass m I)) * n g) =
        Y (n (q (idealClass m I) * g)) := by
  intro t a Y
  refine ⟨?_,?_⟩
  · dsimp [t]; rw [groundSupport_eq,support_card,Ray.target_degree q hq]
  obtain ⟨n,hn,ho⟩ := C.groundSamples q hq p hx
  choose b hb using fun g => C.multiplier_exists t (a g)
  have he (u g : G) (r : ℕ) (hr : C.Mark t (a g) r) :
      C.Mark t (a (u*g)) (b u * r) ∧ Y (b u * r) = Y (n (u*g)) := by
    have hl : C.Mark t (a (u*g)) (b u * r) := by
      rw [map_mul]; exact C.mark_mul hr (hb u)
    exact ⟨hl,(C.wave_mark _ hl).trans (C.wave_mark _ (hn _)).symm⟩
  refine ⟨n,b,hn,hb,ho,⟨⟨_,C.value_mem hx (Ray.target q) 1⟩,?_,C.normal hx _⟩,
    he,fun _ g => (he _ g _ (hn _)).2⟩
  have hg := C.wave_eq hx (Ray.target q) ((C.groundMark_iff q hq p hx 1 (n 1)).mp (hn 1))
  rw [map_one] at hg
  exact hg.symm

end Code

/-- One fixed two-variable holomorphic function works with the SAME ground
parameter and compatible special points for all finite abelian extensions.
No external trace is used to get a generator or one of its translates. -/
theorem integer_arguments :
    ∃ Y : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => Y z.1 z.2) {z | ‖z.1‖ < 1} ∧
      (∀ X : ℂ, ‖X‖ < 1 → ∀ t : ℂ, ‖Y X t‖ ≤ 3 * Real.exp (Real.pi * |t.im|)) ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], ∃ x : K,
        ℚ⟮x⟯ = ⊤ ∧ ‖algebraMap K ℂ x‖ < 1 ∧
        let y : ℕ → ℂ := fun n => Y (algebraMap K ℂ x) n
        (∀ n, FiniteDimensional K K⟮y n⟯ ∧ IsAbelianGalois K K⟮y n⟯) ∧
        (∀ (σ : Gal(ℂ/K)) (s : Finset ℕ), ∃ b : ℕ, 0 < b ∧ ∀ n ∈ s, σ (y n) = y (b*n)) ∧
        ∃ n : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
            Gal(L/K) → ℕ,
          ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
            (∀ g, 0 < n L g ∧ K⟮y (n L g)⟯ = L) ∧
            (∃ z : L, (∀ g : Gal(L/K), (g z : ℂ) = y (n L g)) ∧
              ∀ E : IntermediateField K L, ∃ b : Basis (Gal(L/E)) E L, ∀ h, b h = h z) ∧
            (∀ a : Gal(L/K), ∃ b : ℕ, 0 < b ∧ ∀ g, y (b * n L g) = y (n L (a*g))) ∧
            ∀ (M : IntermediateField K ℂ) [FiniteDimensional K M] [IsAbelianGalois K M],
              M ≤ L → ∀ σ : Gal(ℂ/K),
              let v := y (n L (σ.restrictNormal L))
              (((Algebra.trace M M⟮v⟯ (AdjoinSimple.gen M v) / (finrank M M⟮v⟯ : M)) : M) : ℂ) =
                y (n M (σ.restrictNormal M)) := by
  obtain ⟨C⟩ := codes_exist
  refine ⟨C.wave,C.wave_analytic,fun _ => C.wave_bound,fun K _ _ _ => ?_⟩
  obtain ⟨x,hx⟩ := exists_good K
  refine ⟨x,hx.1,hx.2.1,C.samples_abelian hx.2.1,C.simultaneous hx.2.1,
    fun L _ _ => C.argument hx L,fun L _ _ => ?_⟩
  dsimp only
  refine ⟨fun g => ⟨(C.argument_spec hx L g).1,?_⟩,⟨⟨_,C.value_mem hx L 1⟩,?_,C.normal hx L⟩,
    fun a => ?_,fun M _ _ hle σ => ?_⟩
  · rw [C.at_argument,C.exactField]
  · intro g
    rw [C.at_argument,C.value_projected hx L g,projected,C.trace_self]
  · obtain ⟨b,hb⟩ := C.multiplier_exists (C.support hx L) (C.phases hx L a)
    exact ⟨b,hb.1,fun g => (C.translate hx L (C.argument_spec hx L g) hb).trans
      (C.at_argument hx L _).symm⟩
  · rw [C.at_argument,C.at_argument]
    exact C.trace_compatible hx L M hle σ

#print axioms integer_arguments
#print axioms Code.groundReciprocity
#print axioms Code.trace_intersection
end TorsionFields.RayWave
