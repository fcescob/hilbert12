import Research.Geometry.CMGoodModel
import Research.Geometry.CofiniteComparisonLocal
import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.Uniformisation.LieChartDerivative
import Lib.General.Geometry.SerreTheorem

/-! Specialization of the CM type in a single arithmetic Lie chart. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety Matrix Filter
open scoped Classical
set_option maxHeartbeats 2000000

section Tangent
open TrivSqZeroExt
variable {k : Type} [Field k] {A : Over (Spec (.of k))} [AddObj A]

/-- The differential at zero vanishes: all lifts of the identity over the
ordinary dual numbers map to the identity. -/
def KillsTangent (f : A ⟶ A) : Prop :=
  ∀ y : specOver k (DualNumber k) ⟶ A,
    IsInfinitesimal (CommRingCat.ofHom (fstHom k k k).toRingHom) y → y ≫ f = 0

/-- Testing on the dual numbers suffices to kill every column of the
matrix in any Lie chart at zero. -/
theorem KillsTangent.matrix_eq_zero {O ι : Type} [Ring O] [ModuleObj O A]
    [Fintype ι] [DecidableEq ι] {a : O} (h : KillsTangent (a • 𝟙 A))
    {W : A.left.Opens} {z : ι → Γ(A.left,W)} {m : O → Matrix ι ι k}
    (H : IsLieChart A (𝟙 _) W z m) : m a = 0 := by
  let φ := CommRingCat.ofHom (inlHom k k)
  have ht : Spec.map φ ≫ 𝟙 _ = specMap (inlHom k k) := Category.comp_id _
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨y, ⟨hy, hv⟩, -⟩ := H.isEtaleChart.existsUnique_tangentCoords_eq
    (H.zero_landsIn ht) isSqZeroExt_fstHom (fun i ↦ inr (v i)) (by simp)
  have hz : a • y = 0 := by
    have hz := h y hy
    rw [ModuleObj.comp_smul, Category.comp_id] at hz
    exact hz
  have act := H.tangentCoords_smul ht hy a
  rw [hz, tangentCoords_zero, hv] at act
  funext i
  simpa [φ, mulVec, dotProduct, snd_sum] using
    congrArg TrivSqZeroExt.snd (congrFun act.symm i)

variable {p h : ℕ} [Fact p.Prime] [CharP k p]

/-- Every positive iterate of absolute Frobenius on the dual numbers
factors through the residue field. -/
private lemma dual_frobenius_factor (hh : h ≠ 0) (hp : (p : DualNumber k) = 0) :
    specMap (frobPow hp h) =
      specMap ((inlHom k k).comp (frobPow (CharP.cast_eq_zero k p) h)) ≫
        specMap (fstHom k k k).toRingHom := by
  symm
  apply ModelDescent.spMap_comp_eq
  apply RingHom.ext
  intro x
  change inl (x.fst ^ (p ^ h)) = x ^ (p ^ h)
  apply TrivSqZeroExt.ext
  · simp
  · simp [snd_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_pow hh]

/-- The two maps from the dual numbers agree after absolute Frobenius. -/
lemma comp_absFrobenius_of_infinitesimal (hh : h ≠ 0)
    {y : specOver k (DualNumber k) ⟶ A}
    (hy : IsInfinitesimal (CommRingCat.ofHom (fstHom k k k).toRingHom) y) :
    y.left ≫ absFrobenius (l := p) h A =
      (0 : specOver k (DualNumber k) ⟶ A).left ≫ absFrobenius (l := p) h A := by
  let red := specMap (fstHom k k k).toRingHom
  let r : Over.mk (red ≫ (specOver k (DualNumber k)).hom) ⟶ specOver k (DualNumber k) :=
    Over.homMk red rfl
  have e : red ≫ y.left = red ≫ (0 : specOver k (DualNumber k) ⟶ A).left :=
    congrArg CommaMorphism.left (show r ≫ y = r ≫ 0 from hy.trans (AddMonObj.comp_zero r).symm)
  rw [comp_absFrobenius, comp_absFrobenius, dual_frobenius_factor hh, Category.assoc,
    Category.assoc, e]

/-- Relative Frobenius into a twist kills the tangent space, hence so
does any additive endomorphism factoring through it. The pullback need
not be the chosen categorical pullback and the field need not be perfect. -/
theorem killsTangent_of_frobenius_comp {B : Over (Spec (.of k))} {F : A ⟶ B}
    {π : B.left ⟶ A.left} {s : Spec (.of k) ⟶ Spec (.of k)}
    (twist : IsPullback π B.hom A.hom s) (hh : h ≠ 0)
    (frob : F.left ≫ π = absFrobenius (l := p) h A)
    {c : B ⟶ A} {f : A ⟶ A} [IsAdditive f] (eqn : F ≫ c = f) : KillsTangent f := by
  intro y hy
  have e : y ≫ F = 0 ≫ F := by
    apply Over.OverMorphism.ext
    apply twist.hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, frob]
      exact comp_absFrobenius_of_infinitesimal hh hy
    · exact (Over.w _).trans (Over.w _).symm
  calc y ≫ f = (y ≫ F) ≫ c := by rw [Category.assoc, eqn]
    _ = 0 := by rw [e, Category.assoc, eqn, AddMonObj.zero_comp]

end Tangent

/-- Evaluate the characteristic determinant over the integral ring, then
reduce. There is no need to reduce the eigenvector or a diagonalizing basis. -/
private lemma eigenvalue_reduces_to_zero {R k ι : Type} [CommRing R] [Field k]
    [Fintype ι] [DecidableEq ι] (i : R →+* ℂ) (hi : Function.Injective i)
    (ρ : R →+* k) (M : Matrix ι ι R) (hM : M.map ρ = 0) (t : R)
    {v : ι → ℂ} (hv : v ≠ 0) (he : M.map i *ᵥ v = i t • v) : ρ t = 0 := by
  have scalar {S : Type} [CommRing S] (f : R →+* S) :
      f.mapMatrix (t • (1 : Matrix ι ι R)) = f t • (1 : Matrix ι ι S) := by
    ext j l
    by_cases h : j = l <;> simp [RingHom.mapMatrix_apply, h]
  have hd : (t • (1 : Matrix ι ι R) - M).det = 0 := by
    apply hi
    rw [RingHom.map_det, map_zero, map_sub, scalar, RingHom.mapMatrix_apply]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]⟩
  have h := congrArg ρ hd
  rw [RingHom.map_det, map_zero, map_sub, scalar, RingHom.mapMatrix_apply, hM, sub_zero,
    det_smul, det_one, mul_one] at h
  exact by_contra fun hn ↦ (pow_ne_zero _ hn) h

variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}

/-- Away from one finite set, for every marked special fibre, vanishing on
the tangent space forces every CM eigenvalue to vanish under reduction.
The ring `R` can be any subring of the complex numbers over the local base. -/
theorem GoodModel.eventually_lie_reduction (G : GoodModel E L η) :
    ∀ᶠ v : Place L in cofinite, ∀ {R : Type} [CommRing R] (i : R →+* ℂ),
      Function.Injective i → ∀ j : 𝓞 L →+* R,
      i.comp j = η.comp (algebraMap (𝓞 L) L) → (∀ x : 𝓞 L, x ∉ v.asIdeal → IsUnit (j x)) →
      ∀ {k : Type} [Field k] (ρ : R →+* k) {B : Over (Spec (.of k))} [AddObj B]
        [ModuleObj (𝓞 E) B] {q : (Over.map (specMap (ρ.comp j))).obj B ⟶ G.A},
      IsGroupBaseChange (R := 𝓞 E) (specMap (ρ.comp j)) q →
      ∀ a : 𝓞 E, KillsTangent (a • 𝟙 B) →
      ∀ (w : InfinitePlace E) (t : R), i t = Φ w (a : E) → ρ t = 0 := by
  obtain ⟨r, e, W, z, m, he, chart⟩ := ModelDescent.exists_arithmetic_lie_chart
    (O := 𝓞 E) (η.comp (algebraMap (𝓞 L) L)) G.A G.dim
  have hr : r ≠ 0 := by
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map e
    exact fun h ↦ hu.ne_zero ((congrArg (e.comp (algebraMap (𝓞 L) (Localization.Away r))) h).trans
      (map_zero _))
  have hc := chart e
  rw [he] at hc
  let F (a : 𝓞 E) : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Φ j.1 (a : E) • ContinuousLinearMap.proj j
  obtain ⟨D, -, equiv⟩ := G.u.exists_lieChartDerivative (F := F) G.action hc G.cartesian (by simp)
  filter_upwards [PlaceLocal.eventually_avoid r hr] with v hv
  intro R _ i hi j hj unit k _ ρ B _ _ q hq a ha w t ht
  let b : Localization.Away r →+* R := IsLocalization.Away.lift r (unit r hv)
  have hb : b.comp (algebraMap (𝓞 L) (Localization.Away r)) = j :=
    IsLocalization.Away.lift_comp r (unit r hv)
  have hgen : i.comp b = e := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    rw [RingHom.comp_assoc, hb, hj, he]
  have hsp := chart (ρ.comp b)
  rw [RingHom.comp_assoc, hb, ← Category.id_comp (specMap (ρ.comp j))] at hsp
  have zero := ha.matrix_eq_zero (IsLieChart.baseChange (s' := 𝟙 _) hq hsp)
  let x : InfinitePlace E × Unit → ℂ := Pi.single (w, ()) 1
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by simpa [x] using congrFun h (w, ()))
  have eigen : F a x = i t • x := by
    funext l
    change Φ l.1 (a : E) * x l = i t * x l
    by_cases h : l = (w, ())
    · rw [h, ht]
    · simp [x, Pi.single_eq_of_ne h]
  apply eigenvalue_reduces_to_zero i hi ρ ((m a).map b) zero t (v := D x)
    (fun h ↦ hx (D.injective (h.trans D.map_zero.symm)))
  change (m a).map (i.comp b) *ᵥ D x = i t • D x
  rw [hgen, ← equiv, eigen, map_smul]

/-- An embedding sends every algebraic integer into every valuation
subring of the target field. -/
def integerEmbedding {K T : Type} [Field K] [NumberField K] [Field T]
    (V : ValuationSubring T) (σ : K →+* T) : 𝓞 K →+* V :=
  (σ.comp (algebraMap (𝓞 K) K)).codRestrict V.toSubring fun x ↦ by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V) (K := T)
      (((IsIntegral.of_finite ℤ x).map (σ.comp (algebraMap (𝓞 K) K)).toIntAlgHom).tower_top
        (A := V))
    exact hy ▸ y.property

/-- At every valuation extending a good place through `η`, all the chosen
CM embeddings of a scalar with zero differential belong to the maximal ideal. -/
theorem GoodModel.eventually_cmType_valuation_lt_one (G : GoodModel E L η) :
    ∀ᶠ v : Place L in cofinite, ∀ (V : ValuationSubring ℂ),
      (∀ x : 𝓞 L, V.valuation (η x) < 1 ↔ x ∈ v.asIdeal) →
      ∀ {k : Type} [Field k] (ρ : V →+* k) {B : Over (Spec (.of k))} [AddObj B]
        [ModuleObj (𝓞 E) B]
        {q : (Over.map (specMap (ρ.comp (integerEmbedding V η)))).obj B ⟶ G.A},
      IsGroupBaseChange (R := 𝓞 E) (specMap (ρ.comp (integerEmbedding V η))) q →
      ∀ a : 𝓞 E, KillsTangent (a • 𝟙 B) → ∀ w : InfinitePlace E, V.valuation (Φ w a) < 1 := by
  filter_upwards [G.eventually_lie_reduction] with v good
  intro V hv k _ ρ B _ _ q hq a ha w
  have units (x : 𝓞 L) (hx : x ∉ v.asIdeal) : IsUnit (integerEmbedding V η x) := by
    rw [← IsLocalRing.notMem_maximalIdeal, V.valuation_lt_one_iff]
    exact mt (hv x).mp hx
  have zero := good V.subtype V.subtype_injective (integerEmbedding V η) rfl units ρ hq a ha w
    (integerEmbedding V (Φ w) a) rfl
  apply (V.valuation_lt_one_iff (integerEmbedding V (Φ w) a)).mp
  exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦ (h.map ρ).ne_zero zero

#print axioms KillsTangent.matrix_eq_zero
#print axioms killsTangent_of_frobenius_comp
#print axioms GoodModel.eventually_lie_reduction
#print axioms GoodModel.eventually_cmType_valuation_lt_one
end TorsionFields.Geometry.CMModel
