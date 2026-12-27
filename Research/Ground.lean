import Research.Direct
import Universal.Program
import Universal.CutoffTest

/-! Select the first packet of each character using only simultaneous ground
rows. A single covered level bounds the prefix of the stream to survey. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open Finset Hilbert12 Complex
open scoped Classical TorsionFields.Ray

variable (C : Code) {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {A : Budget.Data x} {m : Modulus K} {G : Type} [Group G] [Fintype G]
  (q : RayClass m →* G) (hq : Function.Surjective q)

def letters (P : Packet) (j : Fin P.k) := (P.u.2 j).1

abbrev PacketRow (G : Type) (P : Packet) :=
  Ground.Entry G (Ground.modulus P.k (letters P)) (letters P)

/-- Read the sign and the individual shifts, without using the label column. -/
def rowMode (P : Packet) (r : PacketRow G P) : ℂ :=
  (I ^ r.2.1.val.val / I) ^ P.u.1.val * ∏ j, (r.2.2 j).val.val ^ (P.u.2 j).2.val

def groundRows (P : Packet) (p : Ground.Plan A m P.k) : Finset (PacketRow G P) :=
  letI : NeZero P.k := ⟨by have := P.hk; omega⟩
  (Set.toFinite (↑((p P.k le_rfl (letters P)).image q) : Set (PacketRow G P))).toFinset

lemma mem_groundRows (P : Packet) (p : Ground.Plan A m P.k) (r : PacketRow G P) :
    r ∈ groundRows q P p ↔ r ∈ (p P.k le_rfl (letters P)).image q :=
  Set.Finite.mem_toFinset _

def Passes (χ : G →* ℂ) (P : Packet) (p : Ground.Plan A m P.k) : Prop :=
  ∀ r ∈ groundRows q P p, χ r.1 = rowMode P r

private lemma passes_recode {H : Type} [Group H] (u : G ≃* H) (χ : G →* ℂ)
    (P : Packet) (p : Ground.Plan A m P.k) :
    Passes q χ P p ↔ ∀ r ∈ Ground.tables (u.toMonoidHom.comp q) p P.k le_rfl (letters P),
      (χ.comp u.symm.toMonoidHom) r.1 = rowMode P r := by
  simp only [Passes, mem_groundRows, Ground.tables, ← Ground.image_recode]
  constructor
  · rintro h _ ⟨r, hr, rfl⟩
    change χ (u.symm (u r.1)) = rowMode P r
    rw [MulEquiv.symm_apply_apply]; exact h r hr
  · intro h r hr
    have he := h _ ⟨r, hr, rfl⟩
    change χ (u.symm (u r.1)) = rowMode P r at he
    rwa [MulEquiv.symm_apply_apply] at he

section Correctness
variable (hx : Good x)

private lemma rowMode_tuple (P : Packet) [NeZero P.k] (L : IntermediateField K ℂ) [Normal K L]
    (σ : Gal(ℂ/K)) :
    rowMode P (Ground.tuple x hx.2.1 L (Ground.modulus P.k (letters P)) (letters P) σ) =
      P.character x hx.2.1 σ := by
  have hI : I ^ Ground.modulus P.k (letters P) = 1 := by
    obtain ⟨d,hd⟩ := Ground.four_dvd P.k (letters P)
    rw [hd,pow_mul,I_pow_four,one_pow]
  rw [rowMode,show (Ground.tuple x hx.2.1 L (Ground.modulus P.k (letters P)) (letters P) σ).2.1 =
      cyc (Ground.modulus P.k (letters P)) σ.toRingEquiv from rfl, ← cyc_spec σ.toRingEquiv hI]
  rfl

/-- The extension is used only to certify the finite row test. -/
theorem passes_iff (χ : G →* ℂ) (i : ℕ) (p : Ground.Plan A m (C.packet i).k) :
    Passes q χ (C.packet i) p ↔
      C.Reads hx (Ray.target q) (χ.comp (Ray.identify q hq).symm.toMonoidHom) i := by
  let : NeZero (C.packet i).k := ⟨by have := (C.packet i).hk; omega⟩
  rw [passes_recode q (Ray.identify q hq), Ground.surveyed_table q hq hx.2.1 p]
  constructor
  · intro h σ
    exact (rowMode_tuple hx (C.packet i) (Ray.target q) σ).symm.trans (h _ ⟨σ,rfl⟩).symm
  · rintro h _ ⟨σ,rfl⟩
    rw [rowMode_tuple hx]; exact (h σ).symm

end Correctness

/-- First literal occurrence, independent of the arithmetic meaning of a packet. -/
def occurrence (P : Packet) := Nat.find (C.exhaustive P)

lemma occurrence_spec (P : Packet) :
    C.packet (C.occurrence P) = P ∧ ∀ j < C.occurrence P, C.packet j ≠ P :=
  ⟨Nat.find_spec (C.exhaustive P),fun _ hj => Nat.find_min _ hj⟩

def wordBound (k : ℕ) (hk : 2 ≤ k) :=
  univ.sup fun u : Word k => C.occurrence ⟨k,hk,u⟩

/-- Scan until all words of the certified level have appeared. The quotient
enters this bound only by its order. -/
def groundBound (A : Budget.Data x) (m : Modulus K) (h : ℕ) :=
  C.wordBound (Budget.level A m h) ((Budget.two_le_R _).trans (Budget.level_ready A m h).order)

abbrev GroundPlans (A : Budget.Data x) (m : Modulus K) (h : ℕ) :=
  ∀ i : Fin (C.groundBound A m h + 1), Ground.Plan A m (C.packet i.val).k

/-- Only the plans in the finite prefix are inputs; they can all use bounded primes. -/
theorem exists_groundPlans (hx : Good x) (A : Budget.Data x) (m : Modulus K) (h : ℕ) :
    ∃ p : C.GroundPlans A m h, ∀ i, Ground.Bounded (p i) := by
  have hs (i : Fin (C.groundBound A m h + 1)) :
      ∃ p : Ground.Plan A m (C.packet i.val).k, Ground.Bounded p := by
    let : NeZero (C.packet i.val).k := ⟨by have := (C.packet i.val).hk; omega⟩
    exact Ground.bounded_plan hx.2.1 A m _
  exact Classical.axiomOfChoice hs

variable (p : C.GroundPlans A m (Nat.card G))

def passing (χ : G →* ℂ) : Finset ℕ :=
  (univ.filter fun i : Fin (C.groundBound A m (Nat.card G) + 1) =>
    Passes q χ (C.packet i.val) (p i)).image Fin.val

variable (hx : Good x)

include hq in
omit [Fintype G] in
theorem index_le_groundBound (A : Budget.Data x) (χ : Gal(Ray.target q/K) →* ℂ) :
    C.index hx (Ray.target q) χ ≤ C.groundBound A m (Nat.card G) := by
  let k := Budget.level A m (Nat.card G)
  have hk : 2 ≤ k := (Budget.two_le_R _).trans (Budget.level_ready A m _).order
  have hcov : Covered x (Ray.target q) k :=
    Budget.effective_coverage A hx.2.1 (Ray.quotient_le m q.ker) (hx.compatible _) (by
      rw [Ray.target_degree q hq]; exact Budget.level_ready A m _)
  obtain ⟨u,hu⟩ := hcov χ
  let P : Packet := ⟨k,hk,u⟩
  have hr : C.Reads hx (Ray.target q) χ (C.occurrence P) := by
    intro σ
    unfold modeAt
    rw [(C.occurrence_spec P).1]
    exact (hu σ).symm
  exact (Nat.find_min' (C.exists_read hx (Ray.target q) χ) hr).trans
    (le_sup (f := fun v : Word k => C.occurrence ⟨k,hk,v⟩) (mem_univ u))

lemma mem_passing (χ : G →* ℂ) (i : ℕ) :
    i ∈ C.passing q p χ ↔ i ≤ C.groundBound A m (Nat.card G) ∧
      C.Reads hx (Ray.target q) (χ.comp (Ray.identify q hq).symm.toMonoidHom) i := by
  rw [passing,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Nat.le_of_lt_succ j.isLt,(C.passes_iff q hq hx χ j.val (p j)).mp (mem_filter.mp hj).2⟩
  · rintro ⟨hi,hr⟩
    let j : Fin (C.groundBound A m (Nat.card G) + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(C.passes_iff q hq hx χ i (p j)).mpr hr⟩,rfl⟩

lemma index_mem_passing (χ : G →* ℂ) :
    C.index hx (Ray.target q) (χ.comp (Ray.identify q hq).symm.toMonoidHom) ∈ C.passing q p χ :=
  (C.mem_passing q hq p hx χ _).mpr ⟨C.index_le_groundBound q hq hx A _,C.reads_index hx _ _⟩

/-- A minimum of a finite set of integers. Only the proof of nonemptiness
uses coverage and the Artin identification. -/
def groundIndex (χ : G →* ℂ) :=
  (C.passing q p χ).min' ⟨_,C.index_mem_passing q hq p hx χ⟩

theorem groundIndex_eq (χ : G →* ℂ) : C.groundIndex q hq p hx χ =
    C.index hx (Ray.target q) (χ.comp (Ray.identify q hq).symm.toMonoidHom) := by
  apply le_antisymm (min'_le _ _ (C.index_mem_passing q hq p hx χ))
  exact Nat.find_min' _ ((C.mem_passing q hq p hx χ _).mp (min'_mem _ _)).2

theorem groundIndex_injective : Function.Injective (C.groundIndex q hq p hx) := by
  intro χ ψ he
  rw [groundIndex_eq,groundIndex_eq] at he
  ext g
  simpa using DFunLike.congr_fun (C.index_injective hx (Ray.target q) he) (Ray.identify q hq g)

theorem groundIndex_eq_iff (χ : G →* ℂ) (i : ℕ) :
    C.groundIndex q hq p hx χ = i ↔ i ∈ C.passing q p χ ∧ ∀ j < i, j ∉ C.passing q p χ := by
  constructor
  · rintro rfl
    exact ⟨min'_mem _ _,fun j hj h => (not_le_of_gt hj) (min'_le _ j h)⟩
  · rintro ⟨hi,hmin⟩
    exact le_antisymm (min'_le _ _ hi) (le_of_not_gt fun h => hmin _ h (min'_mem _ _))

/-- Enumerate characters as homomorphisms to a finite group of roots. -/
def groundCharacters (G : Type) [Group G] [Fintype G] : Finset (G →* ℂ) :=
  let S := rootsOfUnity (Fintype.card G) ℂ
  have : Finite (G →* S) := .of_injective _ DFunLike.coe_injective
  letI := Fintype.ofFinite (G →* S)
  univ.image fun ψ : G →* S => (Units.coeHom ℂ).comp (S.subtype.comp ψ)

lemma mem_groundCharacters (χ : G →* ℂ) : χ ∈ groundCharacters G := by
  let S := rootsOfUnity (Fintype.card G) ℂ
  have he (g : G) : χ.toHomUnits g ∈ S := by
    rw [_root_.mem_rootsOfUnity,← map_pow,pow_card_eq_one,map_one]
  apply mem_image.mpr
  exact ⟨χ.toHomUnits.codRestrict S he,by simp,rfl⟩

def groundSupport := (groundCharacters G).image (C.groundIndex q hq p hx)

lemma mem_groundSupport (i : ℕ) : i ∈ C.groundSupport q hq p hx ↔
    ∃ χ, C.groundIndex q hq p hx χ = i := by
  simp only [groundSupport,mem_image,mem_groundCharacters,true_and]

theorem groundSupport_eq : C.groundSupport q hq p hx = C.support hx (Ray.target q) := by
  ext i
  rw [mem_groundSupport,mem_support]
  constructor
  · rintro ⟨χ,rfl⟩; exact ⟨_,(C.groundIndex_eq q hq p hx χ).symm⟩
  · rintro ⟨ψ,hψ⟩
    refine ⟨ψ.comp (Ray.identify q hq).toMonoidHom,?_⟩
    rw [groundIndex_eq,← hψ]
    congr 1
    ext g
    simp

/-- The product is over either a singleton or the empty set. -/
def groundFrequency (i : ℕ) : G →* ℂ :=
  ∏ χ ∈ (groundCharacters G).filter (fun χ => C.groundIndex q hq p hx χ = i), χ

lemma groundFrequency_index (χ : G →* ℂ) :
    C.groundFrequency q hq p hx (C.groundIndex q hq p hx χ) = χ := by
  have he : (groundCharacters G).filter (fun ψ =>
      C.groundIndex q hq p hx ψ = C.groundIndex q hq p hx χ) = {χ} := by
    ext ψ
    rw [mem_filter,mem_singleton,(C.groundIndex_injective q hq p hx).eq_iff]
    exact and_iff_right (mem_groundCharacters ψ)
  rw [groundFrequency,he,prod_singleton]

lemma groundFrequency_eq (i : ℕ) : C.groundFrequency q hq p hx i =
    (C.frequency hx (Ray.target q) i).comp (Ray.identify q hq).toMonoidHom := by
  by_cases h : i ∈ C.groundSupport q hq p hx
  · obtain ⟨χ,rfl⟩ := (C.mem_groundSupport q hq p hx i).mp h
    rw [groundFrequency_index,groundIndex_eq,frequency_index]
    ext g
    simp
  · have he : (groundCharacters G).filter (fun χ => C.groundIndex q hq p hx χ = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun χ hχ => h (mem_image.mpr ⟨χ,mem_filter.mp hχ⟩)
    rw [groundFrequency,he,prod_empty]
    rw [groundSupport_eq] at h
    simp [frequency,h]

lemma groundFrequency_pow (g : G) (i : ℕ) :
    C.groundFrequency q hq p hx i g ^ (C.packet i).width = 1 := by
  rw [groundFrequency_eq,MonoidHom.comp_apply]
  exact C.freq_pow hx _ _ _

def groundPhases : G →* C.Labels where
  toFun g i := rootsOfUnity.mkOfPowEq _ (C.groundFrequency_pow q hq p hx g i)
  map_one' := funext fun i => rootsOfUnity.coe_injective (map_one (C.groundFrequency q hq p hx i))
  map_mul' g h := funext fun i => rootsOfUnity.coe_injective (map_mul (C.groundFrequency q hq p hx i) g h)

theorem groundPhases_eq (g : G) : C.groundPhases q hq p hx g =
    C.phases hx (Ray.target q) (Ray.identify q hq g) := by
  funext i
  exact rootsOfUnity.coe_injective (DFunLike.congr_fun (C.groundFrequency_eq q hq p hx i) g)

theorem groundPhases_index (g : G) (χ : G →* ℂ) :
    (C.groundPhases q hq p hx g (C.groundIndex q hq p hx χ)).val.val = χ g := by
  rw [groundPhases_eq,groundIndex_eq]
  change C.frequency hx (Ray.target q) (C.index hx (Ray.target q) _) (Ray.identify q hq g) = _
  rw [frequency_index,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]

theorem groundMark_iff (g : G) (n : ℕ) :
    C.Mark (C.groundSupport q hq p hx) (C.groundPhases q hq p hx g) n ↔
      C.Mark (C.support hx (Ray.target q)) (C.phases hx (Ray.target q) (Ray.identify q hq g)) n := by
  rw [groundSupport_eq,groundPhases_eq]

def groundValue (g : G) :=
  C.sample (algebraMap K ℂ x) (C.groundSupport q hq p hx) (C.groundPhases q hq p hx g)

theorem groundValue_eq (g : G) : C.groundValue q hq p hx g =
    C.value hx (Ray.target q) (Ray.identify q hq g) := by
  rw [groundValue,groundSupport_eq,groundPhases_eq,value]

theorem groundOutput : Ray.Output q hq (C.groundValue q hq p hx 1) (C.groundValue q hq p hx) := by
  rw [groundValue_eq,map_one]
  exact Ray.output q hq (C.traceConclusion hx _) fun g =>
    (C.groundValue_eq q hq p hx g).trans (C.value_projected hx _ _)

/-- Simultaneous integer samples, with the whole Artin-labelled output. -/
theorem groundSamples : ∃ n : G → ℕ,
    (∀ g, C.Mark (C.groundSupport q hq p hx) (C.groundPhases q hq p hx g) (n g)) ∧
    Ray.Output q hq (C.wave (algebraMap K ℂ x) (n 1))
      (fun g => C.wave (algebraMap K ℂ x) (n g)) := by
  choose n hn using fun g =>
    C.mark_exists (C.groundSupport q hq p hx) (C.groundPhases q hq p hx g)
  have he (g : G) : C.wave (algebraMap K ℂ x) (n g) = C.groundValue q hq p hx g :=
    C.wave_mark _ (hn g)
  refine ⟨n,hn,?_⟩
  simp_rw [he]
  exact C.groundOutput q hq p hx

end TorsionFields.RayWave.Code
