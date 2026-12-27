import Research.Geometry.ChartAxis
import Research.Geometry.SplitPlaceTransport
import Research.Geometry.PrincipalWeights
import Research.Geometry.TangentMatrixChange

/-! Read all return characters at one split prime. The first grid at each
conjugate place excludes second roots on every axis of the original chart. -/
noncomputable section
namespace TorsionFields.Geometry.Model.GridWeights
open AlgebraicGeometry Hilbert12 Hilbert12.NyllBridge NumberField SplitValuations
open SplitPlaceTransport TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] [IsGalois ℚ D] {Y : Model K} {Z : Y.Pt D}
  {J : Type} [Fintype J] [DecidableEq J]

/-- The diagonal realizes the same labeled characters at every return. -/
structure Frame (χ : J → Y.returnSubmonoid Z →* Dˣ) {p : ℕ} [Fact p.Prime]
    (ι : D →+* ℚ_[p]) (v : Place K) where
  chart : Y.SplitChart Z ι v J
  diag : chart.Diagonal
  value : ∀ a k, (diag.value a k : ℚ_[p]) = ι (χ k a).val

/-- The prime indexed by `g • e` at `W` is the base prime at the place
obtained by acting on `W` by the restriction of `g⁻¹`. -/
structure Family (i : D →ₐ[K] ℂ) (j : Emb K → K →ₐ[ℚ] D)
    (χ : J → Y.returnSubmonoid Z →* Dˣ) (m : Modulus K) where
  p : Nat.Primes
  W : Place D
  hs : FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p)
  hW : finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p
  hj : ∀ τ, (i.restrictScalars ℚ).comp (j τ) = τ
  away : ∀ τ, (contract (j τ) W).asIdeal ∈ PrimeTo m
  base : Frame χ (embedding hs hW) (contract (j (IsScalarTower.toAlgHom ℚ K ℂ)) W)
  above : ∀ g : Aut, Frame χ (embedding hs
    ((finitePlaceBelow_finitePlaceEquiv (restrictAut (i.restrictScalars ℚ) g⁻¹) W).trans hW))
    (contract (j (g • IsScalarTower.toAlgHom ℚ K ℂ)) W)

variable {i : D →ₐ[K] ℂ} {j : Emb K → K →ₐ[ℚ] D}
  {χ : J → Y.returnSubmonoid Z →* Dˣ} {m : Modulus K}

/-- Assemble the charts without imposing a common `K`-algebra structure on `ℚ_[p]`. -/
theorem nonempty_family (hj : ∀ τ, (i.restrictScalars ℚ).comp (j τ) = τ)
    {p : Nat.Primes} {W : Place D}
    (hs : FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p))
    (hW : finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p)
    (hm : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = RayClass.rationalPrime p →
      v ∉ (finiteExponents m).support)
    (hc : ∀ ι : D →+* ℚ_[p], Nonempty (Frame χ ι (center (ι.comp (algebraMap K D))))) :
    Nonempty (Family i j χ m) := by
  let e := IsScalarTower.toAlgHom ℚ K ℂ
  have hej : j e = IsScalarTower.toAlgHom ℚ K D := by
    apply AlgHom.ext
    intro x
    exact i.injective ((DFunLike.congr_fun (hj e) x).trans (i.commutes x).symm)
  have hframe (V : Place D) (hV : finitePlaceBelow (K := ℚ) V = RayClass.rationalPrime p) :
      Nonempty (Frame χ (embedding hs hV) (contract (j e) V)) := by
    have he : center ((embedding hs hV).comp (algebraMap K D)) = contract (j e) V := by
      rw [hej]
      exact (center_comp _ (IsScalarTower.toAlgHom ℚ K D)).trans
        (congrArg (contract _) (center_embedding hs hV))
    rw [← he]
    exact hc _
  refine ⟨⟨p, W, hs, hW, hj, ?_, (hframe W hW).some, ?_⟩⟩
  · intro τ
    let v := contract (j τ) W
    refine ⟨v.ne_bot, ?_⟩
    by_contra ht
    exact hm v ((below_contract _ _).trans hW) ((mem_finiteExponents_support _ _).mpr
      (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le ht le_sup_left).ge)))
  · intro g
    have hinj : Function.Injective j :=
      Function.LeftInverse.injective (g := fun σ => (i.restrictScalars ℚ).comp σ) hj
    have he := contract_translate hinj (restrictAut (i.restrictScalars ℚ) g⁻¹) (g • e) W
    rw [translate_restrictAut hinj _ hj, inv_smul_smul] at he
    rw [← he]
    exact (hframe _ _).some

namespace Family
variable (F : Family i j χ m)

/-- The labels run through the whole split fiber. Each is a return since it
is the prime operator in a conjugate chart. -/
def prime (τ : Emb K) : Y.returnSubmonoid Z := by
  refine ⟨primeId (contract (j τ) F.W), ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Aut (IsScalarTower.toAlgHom ℚ K ℂ) τ
  exact (F.above g).chart.fixed

lemma mem_domain (k : J) (τ : Emb K) : primeId (contract (j τ) F.W) ∈
    ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).domain :=
  ⟨(F.prime τ).property, F.away τ⟩

lemma value_eq (k : J) (τ : Emb K) :
    ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).value (primeId (contract (j τ) F.W)) =
      χ k (F.prime τ) :=
  IdealCharacter.ofSubmonoid_apply (χ k) _ (F.prime τ).property

def row (k : J) : Row K := {τ | 0 < ord F.W (χ k (F.prime τ))}

lemma base_mem (k : J) : IsScalarTower.toAlgHom ℚ K ℂ ∈ F.row k := by
  apply (SplitPlaceTransport.dvd_iff F.hs F.hW (F.base.value F.base.chart.prime k)).mp
  rw [F.base.diag.slope]
  exact dvd_mul_right _ _

variable [IsProper Y.π]

/-- Nonnegativity uses integrality of the observed diagonal entry, even
when the character value itself is not a global integer. The second grid
then leaves precisely the values zero and one. -/
theorem indicator_eq (k : J) : indicator (F.row k) =
    ordRow ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m) j F.W := by
  funext τ
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Aut (IsScalarTower.toAlgHom ℚ K ℂ) τ
  let a := (F.above g).chart.prime
  have he := F.base.value a k
  have h0 := (exists_integer_iff F.hs F.hW (χ k a)).mp ⟨_, he⟩
  have h2 := mt (sq_dvd_iff F.hs F.hW he).mpr
    (F.base.diag.not_sq_dvd_value_prime (F.above g).diag k)
  rw [ordRow, F.value_eq]
  change indicator (F.row k) _ = ord F.W (χ k a)
  rw [indicator]
  split
  · rename_i h
    change 0 < ord F.W (χ k a) at h
    omega
  · rename_i h
    change ¬0 < ord F.W (χ k a) at h
    omega

include F in
theorem indicator_law (k : J) {b : ℕ} {n : Emb K → ℤ}
    (hw : ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j b n) :
    ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j b
      ((b : ℤ) • indicator (F.row k)) := by
  have hinj : Function.Injective j :=
    Function.LeftInverse.injective (g := fun σ => (i.restrictScalars ℚ).comp σ) F.hj
  rw [F.indicator_eq, ← hw.integral hinj F.hs F.hW (F.mem_domain k)]
  exact hw

#print axioms indicator_eq
#print axioms indicator_law
end Family
end TorsionFields.Geometry.Model.GridWeights
