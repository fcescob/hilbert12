import Research.TypesLogs

/-! CM norm coordinates and the common kernel of the character lattice cut out by units. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open scoped Classical
open Finset

variable {G Ω Δ A : Type*} [CommGroup A]

section Norm
variable [Fintype Ω]

/-- The norm on split coordinates multiplies over the fibers of restriction. -/
def fiberNorm (π : Ω → Δ) (z : Ω → A) (y : Δ) : A := ∏ x ∈ univ.filter (π · = y), z x

theorem character_pullback [Fintype Δ] (π : Ω → Δ) (z : Ω → A) (m : Δ → ℤ) :
    character z (pullback π m) = character (fiberNorm π z) m := by
  change (∏ x, z x ^ m (π x)) = ∏ y, fiberNorm π z y ^ m y
  rw [← prod_fiberwise univ π (fun x => z x ^ m (π x))]
  refine prod_congr rfl fun y _ => ?_
  rw [fiberNorm, ← prod_zpow]
  exact prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem typeProduct_fiberNorm [Fintype Δ] (π : Ω → Δ) (z : Ω → A) (Φ : Set Δ) :
    typeProduct Φ (fiberNorm π z) = character z (pullback π (indicator Φ)) := by
  rw [character_pullback, character_indicator]

end Norm

section Translates
variable [Group G] [MulAction G Ω] {c : G} {Φ : Set Ω}

/-- The type on the Galois closure: the inverse in this definition is essential. -/
def liftType (x₀ : Ω) (Φ : Set Ω) : Set G := {g | g⁻¹ • x₀ ∈ Φ}

theorem liftType_isHalf (hc : c * c = 1)
    (hcentral : ∀ (g : G) (x : Ω), c • g • x = g • c • x)
    (x₀ : Ω) (hΦ : IsHalf (c • ·) Φ) : IsHalf (c * ·) (liftType x₀ Φ) := by
  intro g
  change (c * g)⁻¹ • x₀ ∈ Φ ↔ g⁻¹ • x₀ ∉ Φ
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hc, mul_smul, ← hcentral]
  exact hΦ _

/-- The stabilizer of the chosen embedding stabilizes the lifted type on the left. -/
theorem liftType_stabilizer {x₀ : Ω} {h : G} (hh : h • x₀ = x₀) (g : G) :
    h * g ∈ liftType x₀ Φ ↔ g ∈ liftType x₀ Φ := by
  change (h * g)⁻¹ • x₀ ∈ Φ ↔ g⁻¹ • x₀ ∈ Φ
  rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.mpr hh.symm]

/-- Which source embeddings contribute coordinate `d` in the determinant description:
the type at `g • x₀` is the left translate `g Ψ`. -/
def coordinateSupport (x₀ : Ω) (Ψ : Set G) (d : G) : Set Ω :=
  {x | ∃ g : G, g • x₀ = x ∧ d ∈ (g * ·) '' Ψ}

theorem mem_translate_liftType_iff (x₀ : Ω) (Φ : Set Ω) (d g : G) :
    d ∈ (g * ·) '' liftType x₀ Φ ↔ d⁻¹ • g • x₀ ∈ Φ := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
    exact ha
  · intro h
    refine ⟨g⁻¹ * d, ?_, mul_inv_cancel_left g d⟩
    change (g⁻¹ * d)⁻¹ • x₀ ∈ Φ
    rwa [mul_inv_rev, inv_inv, mul_smul]

/-- At the identity embedding the multiplicity is exactly one, independent of the lift `g`. -/
theorem identity_occurs_once_iff (x₀ : Ω) (Φ : Set Ω) (g : G) :
    (∃! a : G, a ∈ liftType x₀ Φ ∧ g * a = 1) ↔ g • x₀ ∈ Φ := by
  have he : (1 : G) ∈ (g * ·) '' liftType x₀ Φ ↔ g • x₀ ∈ Φ := by
    rw [mem_translate_liftType_iff, inv_one, one_smul]
  rw [← he]
  constructor
  · rintro ⟨a, ⟨ha, he⟩, _⟩
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, ⟨ha, he⟩, fun b hb => mul_left_cancel (hb.2.trans he.symm)⟩

variable [MulAction.IsPretransitive G Ω]

theorem coordinateSupport_liftType (x₀ : Ω) (Φ : Set Ω) (d : G) :
    coordinateSupport x₀ (liftType x₀ Φ) d = {x | d⁻¹ • x ∈ Φ} := by
  ext x
  constructor
  · rintro ⟨g, rfl, h⟩
    exact (mem_translate_liftType_iff x₀ Φ d g).mp h
  · intro h
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    exact ⟨g, rfl, (mem_translate_liftType_iff x₀ Φ d g).mpr h⟩

theorem identity_support (x₀ : Ω) (Φ : Set Ω) :
    coordinateSupport x₀ (liftType x₀ Φ) (1 : G) = Φ := by
  simp [coordinateSupport_liftType]

variable [Fintype Ω]

def normCoordinate (x₀ : Ω) (Ψ : Set G) (d : G) (z : Ω → A) : A :=
  typeProduct (coordinateSupport x₀ Ψ d) z

theorem identity_coordinate (x₀ : Ω) (Φ : Set Ω) (z : Ω → A) :
    normCoordinate x₀ (liftType x₀ Φ) (1 : G) z = typeProduct Φ z := by
  rw [normCoordinate, identity_support]

theorem identity_coordinate_norm [Fintype Δ] (π : Δ → Ω) (x₀ : Ω) (Φ : Set Ω) (z : Δ → A) :
    normCoordinate x₀ (liftType x₀ Φ) (1 : G) (fiberNorm π z) =
      character z (pullback π (indicator Φ)) := by
  rw [identity_coordinate, typeProduct_fiberNorm]

/-- Multiplication by the conjugate coordinate gives the full norm. -/
theorem normCoordinate_mul_conjugate (hc : c * c = 1)
    (hcentral : ∀ (g : G) (x : Ω), c • g • x = g • c • x)
    (hΦ : IsHalf (c • ·) Φ) (x₀ : Ω) (d : G) (z : Ω → A) :
    normCoordinate x₀ (liftType x₀ Φ) d z * normCoordinate x₀ (liftType x₀ Φ) (c * d) z =
      ∏ x, z x := by
  have he : {x : Ω | (c * d)⁻¹ • x ∈ Φ} = {x : Ω | d⁻¹ • x ∉ Φ} := by
    ext x
    simp only [Set.mem_ofPred, mul_inv_rev, inv_eq_of_mul_eq_one_right hc, mul_smul]
    rw [← hcentral]
    exact hΦ _
  rw [normCoordinate, normCoordinate, coordinateSupport_liftType, coordinateSupport_liftType, he]
  simp only [typeProduct, prod_filter, Set.mem_ofPred, ← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by by_cases hx : d⁻¹ • x ∈ Φ <;> simp [hx]

end Translates

section OrbitKernels
variable [Group G] [MulAction G Ω] [Fintype Ω] {c : G}

instance : Fintype (OrbitSpace c Ω) := Fintype.ofFinite _

theorem real_kernel_iff (hc : c * c = 1) (hr : ∀ q : OrbitSpace c Ω, c • q = q)
    (z : Ω → A) :
    (∀ n, AllPairSums c n → character z n = 1) ↔ ∏ x, z x = 1 := by
  constructor
  · intro h
    have he := h (fun _ => 1) ((allPairSums_iff_constant hc hr).mpr ⟨1, fun _ => rfl⟩)
    simpa [character] using he
  · intro h n hn
    obtain ⟨k, hk⟩ := (allPairSums_iff_constant hc hr).mp hn
    simp only [character, hk, prod_zpow, h, one_zpow]

theorem orbit_kernel_iff (hc : c * c = 1) {Φ : Set (OrbitSpace c Ω)}
    (hΦ : IsHalf (c • ·) Φ) (z : Ω → A) :
    (∀ n, AllPairSums c n → character z n = 1) ↔
      (∀ q, fiberNorm (orbitClass c) z q = fiberNorm (orbitClass c) z (c • q)) ∧
        typeProduct Φ (fiberNorm (orbitClass c) z) = 1 := by
  rw [← pair_kernel_iff (orbit_involutive hc) hΦ]
  constructor
  · intro h m hm
    rw [← character_pullback]
    exact h _ ((allPairSums_iff_descends hc).mpr ⟨m, hm, rfl⟩)
  · intro h n hn
    obtain ⟨m, hm, rfl⟩ := (allPairSums_iff_descends hc).mp hn
    exact (character_pullback (orbitClass c) z m).trans (h m hm)

/-- For the whole finite family of types, all coordinates of the composed norms
have exactly the joint kernel of the simultaneous character equations. -/
theorem norm_family_kernel_iff [MulAction.IsPretransitive G Ω] (hc : c * c = 1)
    (hf : ∀ q : OrbitSpace c Ω, c • q ≠ q) (x₀ : OrbitSpace c Ω) (z : Ω → A) :
    (∀ Φ, IsHalf (c • ·) Φ → ∀ d : G,
      normCoordinate x₀ (liftType x₀ Φ) d (fiberNorm (orbitClass c) z) = 1) ↔
      ∀ n, AllPairSums c n → character z n = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_half (orbit_involutive hc) hf
  rw [orbit_kernel_iff hc hΦ, ← common_kernel_iff (orbit_involutive hc) hΦ]
  constructor
  · intro h Ψ hΨ
    rw [← identity_coordinate (G := G) x₀]
    exact h Ψ hΨ 1
  · intro h Ψ hΨ d
    rw [normCoordinate, coordinateSupport_liftType]
    apply h
    intro q
    change d⁻¹ • c • q ∈ Ψ ↔ d⁻¹ • q ∉ Ψ
    rw [← orbit_commute hc]
    exact hΨ _

end OrbitKernels
end TorsionFields.Rigidity.CM
