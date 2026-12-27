import Research.WindowAction
import Research.DensityTail
import Research.WindowCRT
import Research.PositiveWindow

/-! Galois-invariant sampling frequencies. Even a discontinuous predicate of a
raw sample has a limiting frequency. Each value that occurs once occurs with
positive natural density. The bound by the reciprocal-prime tail is uniform
in the predicate, not a continuity or a boundary-measure-zero argument. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet IsMulCommutative
open Filter Topology Finset IntermediateField
namespace Code
variable (C : Code) (hs : C.Sparse)

def sampleLaw (X : ℂ) (P : ℂ → Prop) (k : ℕ) := C.law k (fun a => P (C.windowValue X k a))

private lemma law_mono (k : ℕ) {P Q : C.Window k → Prop} (h : ∀ a, P a → Q a) :
    C.law k P ≤ C.law k Q :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun a _ => h a))) (by positivity)

include hs in
theorem sample_density (X : ℂ) (P : ℂ → Prop) : ∃ d : ℝ,
    HasDensity (fun n => P (C.wave X n)) d ∧ Tendsto (C.sampleLaw X P) atTop (𝓝 d) ∧
    (∀ k, |d - C.sampleLaw X P k| ≤ C.tailMass k) ∧
    (0 < d ↔ ∃ n : ℕ, P (C.wave X n)) := by
  let Q : ℕ → ℕ → Prop := fun k n => P (C.windowValue X k (n : C.Window k))
  have hq (k) : HasDensity (Q k) (C.sampleLaw X P k) :=
    C.window_density k (fun a => P (C.windowValue X k a))
  have he (k n : ℕ) (h : ¬C.exceptional k n) : P (C.wave X n) ↔ Q k n := by
    change _ ↔ P (C.windowValue X k (n : C.Window k))
    rw [C.window_regular X h]
  obtain ⟨d,hd,hl⟩ := C.density_limit hs _ Q _ hq he
  refine ⟨d,hd,hl,fun k => C.density_approx hs _ (Q k) hd (hq k) (he k),?_,?_⟩
  · intro hp
    by_contra! h
    have hz : proportion (fun n => P (C.wave X n)) = fun _ => 0 := by
      funext N
      simp [proportion,h]
    rw [HasDensity,hz] at hd
    exact hp.ne (tendsto_nhds_unique tendsto_const_nhds hd)
  · rintro ⟨n,hn⟩
    obtain ⟨δ,hδ,hw⟩ := C.window_atom_bound hs n
    apply lt_of_lt_of_le hδ
    refine ge_of_tendsto hl ?_
    filter_upwards [hw, C.eventually_no_hit n] with k hk hkn
    refine hk.trans (C.law_mono k ?_)
    intro a ha
    rwa [C.window_at X a ha hkn]

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}
  (hx : ‖algebraMap K ℂ x‖ < 1)

include hs hx in
/-- The probability does not change under *any* field automorphism over K,
including those with no analytic regularity. -/
theorem distribution (P : ℂ → Prop) :
    let y : ℕ → ℂ := fun n => C.wave (algebraMap K ℂ x) n
    ∃ d : ℝ, (0 < d ↔ ∃ n, P (y n)) ∧ ∀ σ : Gal(ℂ/K), HasDensity (fun n => P (σ (y n))) d := by
  let X := algebraMap K ℂ x
  obtain ⟨d,_,hd,_,hp⟩ := C.sample_density hs X P
  refine ⟨d,hp,fun σ => ?_⟩
  obtain ⟨e,he,he',_⟩ := C.sample_density hs X (fun z => P (σ z))
  have hsame : C.sampleLaw X (fun z => P (σ z)) = C.sampleLaw X P := by
    funext k
    obtain ⟨r,hr⟩ := C.window_action hx σ k
    exact C.law_equiv k _ _ r fun a => iff_of_eq (congrArg P (hr a))
  rw [hsame] at he'
  rwa [tendsto_nhds_unique hd he']

include hs in
/-- Every targeted finite abelian field occurs with positive natural density
as an exact, completely normally generated sample field. -/
theorem exact_density [NumberField K] (h : Good x) (L : IntermediateField K ℂ)
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ d : ℝ, 0 < d ∧ ∀ σ : Gal(ℂ/K), HasDensity (fun n =>
      let y := σ (C.wave (algebraMap K ℂ x) n)
      K⟮y⟯ = L ∧ ∃ z : L, (z : ℂ) = y ∧ CompletelyNormal L z) d := by
  obtain ⟨d,hp,hl⟩ := C.distribution hs h.2.1 (fun y => K⟮y⟯ = L ∧
    ∃ z : L, (z : ℂ) = y ∧ CompletelyNormal L z)
  refine ⟨d,hp.mpr ⟨C.argument h L 1,?_⟩,hl⟩
  dsimp only
  rw [C.at_argument]
  exact ⟨C.exactField h L 1,⟨⟨_,C.value_mem h L 1⟩,rfl,C.normal h L⟩⟩

#print axioms distribution
#print axioms exact_density
end Code
end TorsionFields.RayWave
