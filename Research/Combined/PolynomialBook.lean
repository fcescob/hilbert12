import Research.Combined.GroundBooks

/-! Polynomial rows use finite coefficient lists, in increasing order of degree.
Trailing zeroes do not matter, so reading a polynomial never requires a degree test. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Polynomial

section Coefficients
variable {R : Type} [CommRing R]

private def fromCoeffs (l : List R) : R[X] :=
  ∑ j ∈ Finset.range l.length, monomial j (l.getD j 0)

private lemma fromCoeffs_onto : Function.Surjective (fromCoeffs (R := R)) := by
  intro f
  refine ⟨(List.range (f.natDegree + 1)).map f.coeff, ?_⟩
  simp only [fromCoeffs, List.length_map, List.length_range]
  refine Eq.trans (Finset.sum_congr rfl ?_) f.as_sum_range.symm
  intro j hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private lemma fromCoeffs_zero (l : List R) : (fromCoeffs l).coeff 0 = l.getD 0 0 := by
  cases l <;> simp [fromCoeffs, finsetSum_coeff, coeff_monomial]

private def polyBook (B : Book R) : Book R[X] := B.lists.image fromCoeffs fromCoeffs_onto

private lemma evalPolyRow (B : Book R) (φ : R →+* ℂ)
    (hr : ∀ {x : ℕ → R}, Listed B x → Row (fun n => φ (x n)))
    {f : ℕ → R[X]} {z : ℕ → ℂ} (hf : Listed (polyBook B) f) (hz : Row z) :
    Row (fun n => (f n).eval₂ φ (z n)) := by
  obtain ⟨l,hl,e⟩ := hf.lift
  have h := Row.sum_range (b := fun n j => φ ((l n).getD j 0) * z n ^ j) hl.length
    ((hr ((hl.comp .left).get .right 0)).mul ((hz.comp .left).pow .right))
  refine h.congr fun n => ?_
  rw [← e n, fromCoeffs, eval₂_finsetSum]
  simp only [eval₂_monomial]

private lemma evalPolyAlg (φ : R →+* ℂ) (ha : ∀ a, IsAlgebraic ℚ (φ a))
    (f : R[X]) {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (f.eval₂ φ z) := by
  rw [eval₂_eq_sum, sum_def, isAlgebraic_iff_isIntegral]
  exact IsIntegral.sum _ fun j _ => (ha _).isIntegral.mul (hz.isIntegral.pow j)

end Coefficients

variable (K : Type) [Field K] [NumberField K]

def polys : Book K[X] := polyBook (scalars K)
def intPolys : Book (𝓞 K)[X] := polyBook (integers K)

variable {K}

lemma Listed.coeff_zero {f : ℕ → (𝓞 K)[X]} (hf : Listed (intPolys K) f) :
    Listed (integers K) (fun n => (f n).coeff 0) := by
  obtain ⟨l,hl,e⟩ := hf.lift (hf := fromCoeffs_onto)
  exact (hl.get (.const 0) 0).congr fun n => by rw [← e n, fromCoeffs_zero]

variable [Algebra K ℂ]

lemma Listed.aeval {f : ℕ → K[X]} {z : ℕ → ℂ} (hf : Listed (polys K) f) (hz : Row z) :
    Row (fun n => Polynomial.aeval (z n) (f n)) :=
  evalPolyRow (scalars K) (algebraMap K ℂ) (fun h => h.scalar.row) hf hz

lemma Listed.eval₂ {f : ℕ → (𝓞 K)[X]} {z : ℕ → ℂ} (hf : Listed (intPolys K) f) (hz : Row z) :
    Row (fun n => (f n).eval₂ ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) (z n)) :=
  evalPolyRow (integers K) _ (fun h => h.integer.row) hf hz

lemma isAlgebraic_aeval (f : K[X]) {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (aeval z f) :=
  evalPolyAlg (algebraMap K ℂ) Scalar.alg f hz

lemma isAlgebraic_eval₂ (f : (𝓞 K)[X]) {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (f.eval₂ ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) z) :=
  evalPolyAlg ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) (fun a => Scalar.alg (a : K)) f hz

lemma Test.rootOf {z y : ℕ → ℂ} (hz : Row z) (hy : Row y)
    (az : ∀ n, IsAlgebraic ℚ (z n)) (ay : ∀ n, IsAlgebraic ℚ (y n)) :
    Test (fun n => RootOf K (z n) (y n)) := by
  refine Test.allBook (polys K) (p := fun n f => aeval (z n) f = 0 → aeval (y n) f = 0) ?_
  have hf := Listed.read (polys K) Idx.right
  exact ((hf.aeval (hz.comp .left)).eq .zero (fun _ => isAlgebraic_aeval _ (az _))
    (fun _ => isAlgebraic_zero)).imp ((hf.aeval (hy.comp .left)).eq .zero
    (fun _ => isAlgebraic_aeval _ (ay _)) (fun _ => isAlgebraic_zero))

end TorsionFields.Combined
