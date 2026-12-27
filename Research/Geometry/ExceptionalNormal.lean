import Research.Geometry.ExceptionalNormalLocus
import Research.Geometry.NormalAnchorTrees

/-! Lift dense inverse trees on the normalized scheme to the specified complex fiber. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ExceptionalOrbit

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x)
  [IsProper Y.π]

/-- Lift the given complex point with prescribed support upstairs, not merely
some point of its inverse fiber. Every point of the finite complex fiber is closed. -/
theorem exists_normalAct_at (a : Id K) (b : Y.NormalPoint x) (z : Y.normalComponent x)
    (hz : Y.poweredMap fix a z = b.val (closedPoint ℂ)) :
    ∃ q : Y.NormalPoint x, Y.normalAct fix a q = b ∧ q.val (closedPoint ℂ) = z := by
  let f := Y.poweredMap fix a
  obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := b.val)
    z (closedPoint ℂ) hz
  let g := pullback.snd f b.val
  have : IsLocallyArtinian (pullback f b.val) := .of_locallyQuasiFinite g
  have hclosed : IsClosed {t} := isClosed_singleton
  let q := pointOfClosedPoint g t hclosed ≫ pullback.fst f b.val
  have hq : q ≫ f = b.val := by
    unfold q
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  have hb : q ≫ Y.normalBase x = PlaceLocal.sp (algebraMap K ℂ) := by
    rw [← Y.poweredMap_over fix a, ← Category.assoc, show q ≫ Y.poweredMap fix a = _ from hq,
      b.property]
  refine ⟨⟨q, hb⟩, Subtype.ext hq, ?_⟩
  exact (congrArg (pullback.fst f b.val)
    (pointOfClosedPoint_apply g t hclosed (closedPoint ℂ))).trans ht

/-- Outside the exceptional locus for a single prime, its complex inverse
tree meets each nonempty open. This implication needs no common étale open. -/
theorem exists_normalAct_prime_pow_of_notMem (v : Place K) (b : Y.NormalPoint x)
    (hb : b.val (closedPoint ℂ) ∉ Y.normalExceptional fix v)
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ (n : ℕ) (q : Y.NormalPoint x), Y.normalAct fix (primeId v ^ n) q = b ∧
      q.val (closedPoint ℂ) ∈ V := by
  have hd : Dense (inverseOrbit (Y.poweredMap fix (primeId v)) (b.val (closedPoint ℂ))) :=
    not_not.mp hb
  obtain ⟨z, hz, hzV⟩ := hd.exists_mem_open V.isOpen (Set.nonempty_coe_sort.mp ‹Nonempty V›)
  obtain ⟨n, hn⟩ := mem_inverseOrbit.mp hz
  rw [← Y.poweredMap_iterate] at hn
  obtain ⟨q, hq, hqz⟩ := Y.exists_normalAct_at fix _ b z hn
  exact ⟨n, q, hq, hqz.symm ▸ hzV⟩

variable (hm : 0 < m) {W : (Y.normalComponent x).Opens}
  (hd : Dense (W : Set (Y.normalComponent x))) (he : ∀ a, Etale (Y.poweredMap fix a ∣_ W))
include hm hd he

/-- A single inverse point under any ideal suffices. The input may be just a
scheme point: no preferred complex lift of that point is needed. -/
theorem densePrimeTrees_of_preimage (b : Y.NormalPoint x) {a : Id K} {z : Y.normalComponent x}
    (hz : Y.poweredMap fix a z = b.val (closedPoint ℂ)) (hW : z ∈ W) :
    Y.DensePrimeTrees fix b := by
  intro v
  exact Y.exists_normalAct_prime_pow_of_notMem fix v b
    (Y.notMem_normalExceptional_of_preimage fix hm hd he v hW hz)

theorem densePrimeTrees_of_normalAct (b : Y.NormalPoint x) {a : Id K} {q : Y.NormalPoint x}
    (hq : Y.normalAct fix a q = b) (hW : q.val (closedPoint ℂ) ∈ W) :
    Y.DensePrimeTrees fix b := by
  apply Y.densePrimeTrees_of_preimage fix hm hd he b (a := a) _ hW
  exact congrArg (fun p : Y.NormalPoint x ↦ p.val (closedPoint ℂ)) hq

/-- It suffices to be nonexceptional for one prime to have dense complex
inverse trees for every prime. -/
theorem densePrimeTrees_of_notMem (b : Y.NormalPoint x) {v : Place K}
    (hb : b.val (closedPoint ℂ) ∉ Y.normalExceptional fix v) : Y.DensePrimeTrees fix b := by
  intro w
  rw [Y.normalExceptional_eq fix hm hd he v w] at hb
  exact Y.exists_normalAct_prime_pow_of_notMem fix w b hb

#print axioms exists_normalAct_at
#print axioms exists_normalAct_prime_pow_of_notMem
#print axioms densePrimeTrees_of_preimage
#print axioms densePrimeTrees_of_normalAct
#print axioms densePrimeTrees_of_notMem
end TorsionFields.Geometry.Model
