import Research.Packet
import Universal.Coverage

/-! A frequency gets its first packet once, not once per ray field. In
particular the representatives persist when the field is enlarged. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical IsMulCommutative
open Finset Filter IntermediateField
variable (C : Code) {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : Good x) (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]

abbrev modeAt (i : ℕ) := (C.packet i).character x hx.2.1

def Reads (χ : Gal(L/K) →* ℂ) (i : ℕ) : Prop :=
  ∀ σ : Gal(ℂ/K), C.modeAt hx i σ = χ (σ.restrictNormal L)

def First (i : ℕ) := ∀ j < i, C.modeAt hx j ≠ C.modeAt hx i

omit [FiniteDimensional K L] in
lemma reads_iff (χ : Gal(L/K) →* ℂ) (i : ℕ) :
    C.Reads hx L χ i ↔ C.modeAt hx i = χ.comp (AlgEquiv.restrictNormalHom L) :=
  ⟨fun h => MonoidHom.ext h,fun h => DFunLike.congr_fun h⟩

lemma exists_read (χ : Gal(L/K) →* ℂ) : ∃ i, C.Reads hx L χ i := by
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop 2).and
    (coverage hx.1 hx.2.1 L (hx.compatible L))).exists
  obtain ⟨u,hu⟩ := h χ
  obtain ⟨i,hi⟩ := C.exhaustive ⟨k,hk,u⟩
  refine ⟨i,fun σ => ?_⟩
  unfold modeAt
  rw [hi]
  exact (hu σ).symm

def index (χ : Gal(L/K) →* ℂ) := Nat.find (C.exists_read hx L χ)

lemma reads_index (χ : Gal(L/K) →* ℂ) : C.Reads hx L χ (C.index hx L χ) :=
  Nat.find_spec (C.exists_read hx L χ)

lemma index_eq_iff (χ : Gal(L/K) →* ℂ) (i : ℕ) :
    C.index hx L χ = i ↔ C.Reads hx L χ i ∧ ∀ j < i, ¬ C.Reads hx L χ j := by
  refine ⟨?_,fun ⟨h,h'⟩ => le_antisymm (Nat.find_min' _ h) ?_⟩
  · rintro rfl
    exact ⟨C.reads_index hx L χ,fun _ hj => Nat.find_min _ hj⟩
  · exact le_of_not_gt fun hlt => h' _ hlt (C.reads_index hx L χ)

theorem index_injective : Function.Injective (C.index hx L) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro g
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
  exact ((C.reads_index hx L χ σ).symm.trans
    (congrArg (fun i => C.modeAt hx i σ) h)).trans (C.reads_index hx L ψ σ)

omit [NumberField K] in
private theorem finite_characters : Finite (Gal(L/K) →* ℂ) :=
  Finite.of_injective _
    (AddChar.toMonoidHomEquiv (A := Additive Gal(L/K)) (M := ℂ)).symm.injective

def support : Finset ℕ :=
  letI := finite_characters L
  (Set.finite_range (C.index hx L)).toFinset

lemma mem_support (i : ℕ) : i ∈ C.support hx L ↔ ∃ χ, C.index hx L χ = i :=
  Set.Finite.mem_toFinset _

lemma index_mem (χ : Gal(L/K) →* ℂ) : C.index hx L χ ∈ C.support hx L :=
  (C.mem_support hx L _).mpr ⟨χ,rfl⟩

omit [FiniteDimensional K L] in
lemma exists_read_iff (i : ℕ) : (∃ χ, C.Reads hx L χ i) ↔
    L.fixingSubgroup ≤ (C.modeAt hx i).ker := by
  constructor
  · rintro ⟨χ,h⟩ σ hσ
    apply MonoidHom.mem_ker.mpr
    rw [h σ, (AlgEquiv.restrictNormal_eq_one_iff L σ).mpr ((L.mem_fixingSubgroup_iff σ).mp hσ),
      map_one]
  · intro h
    let r : Gal(ℂ/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
    have hk : r.ker ≤ (C.modeAt hx i).toHomUnits.ker := by
      rw [MonoidHom.ker_toHomUnits,show r.ker = _ from L.restrictNormalHom_ker]; exact h
    let χ := r.liftOfSurjective (complex_restrict_surjective L) ⟨_,hk⟩
    refine ⟨(Units.coeHom ℂ).comp χ,fun σ => ?_⟩
    have he : χ (r σ) = (C.modeAt hx i).toHomUnits σ := MonoidHom.liftOfRightInverse_comp_apply ..
    exact (congrArg Units.val he).symm

/-- The intrinsic test for inclusion of a packet in a field. -/
theorem support_iff (i : ℕ) : i ∈ C.support hx L ↔
    C.First hx i ∧ L.fixingSubgroup ≤ (C.modeAt hx i).ker := by
  rw [mem_support, ← exists_read_iff]
  constructor
  · rintro ⟨χ,h⟩
    obtain ⟨hi,hmin⟩ := (C.index_eq_iff hx L χ i).mp h
    refine ⟨fun j hj he => hmin j hj ?_,χ,hi⟩
    rw [reads_iff,he]; exact (C.reads_iff hx L χ i).mp hi
  · rintro ⟨h,χ,hi⟩
    refine ⟨χ,(C.index_eq_iff hx L χ i).mpr ⟨hi,fun j hj hj' => h j hj ?_⟩⟩
    exact ((C.reads_iff hx L χ j).mp hj').trans ((C.reads_iff hx L χ i).mp hi).symm

theorem support_mono (M : IntermediateField K ℂ) [FiniteDimensional K M] [IsAbelianGalois K M]
    (h : M ≤ L) : C.support hx M ⊆ C.support hx L := by
  intro i hi
  obtain ⟨hf,hk⟩ := (C.support_iff hx M i).mp hi
  exact (C.support_iff hx L i).mpr ⟨hf,(fixingSubgroup_le h).trans hk⟩

/-- Inactive positions receive the trivial character. -/
def frequency (i : ℕ) : Gal(L/K) →* ℂ :=
  if h : i ∈ C.support hx L then ((C.mem_support hx L i).mp h).choose else 1

lemma frequency_index (χ : Gal(L/K) →* ℂ) : C.frequency hx L (C.index hx L χ) = χ := by
  rw [frequency,dite_eq_left (C.index_mem hx L χ)]
  exact C.index_injective hx L (((C.mem_support hx L _).mp (C.index_mem hx L χ)).choose_spec)

lemma freq_reads (i : ℕ) (hi : i ∈ C.support hx L) : C.Reads hx L (C.frequency hx L i) i := by
  obtain ⟨χ,rfl⟩ := (C.mem_support hx L i).mp hi
  rw [frequency_index]; exact C.reads_index hx L χ

end TorsionFields.RayWave.Code
