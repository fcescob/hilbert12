import Research.Geometry.TowerFilter
import Research.Geometry.TangentDiskLimit

/-! Pointwise fixation on the complex inverse tower implies convergence on
all generic jets of the integral section, with the coefficient embedding fixed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] {Y : Model K} [IsProper Y.π] {Z : Y.Pt D} (i : D →ₐ[K] ℂ)
  {v : Place K} {r : ℕ} {S : Submonoid (Id K)}

/-- The descended point and the root can be compared over the relative
algebraic closure of `K`. Only this subfield, not `F`, has to embed in `ℂ`. -/
theorem eventually_act_of_tower_inverse {F : Type} [Field F] [Algebra K F]
    (e : D →ₐ[K] F) {Q : Y.Pt F} {n : ℕ} (h : Y.act (primeId v ^ n) Q = Y.change e Z)
    (hr : 0 < r) (hZ : Y.act (primeId v ^ r) Z = Z) :
    ∀ᶠ b : S in Y.towerFilter (Y.change i Z) v S, Y.act b.val Q = Q := by
  have hfin : (Set.range fun a => Y.act a Q).Finite := by
    apply finiteOrbit_of_act Y (a := primeId v ^ n)
    rw [h, Y.finite_orbit_change]
    refine (Y.finite_return_points v hr).subset ?_
    rintro _ ⟨a, rfl⟩
    exact (Y.act_comm _ _ _).trans (congrArg (Y.act a) hZ)
  obtain ⟨E, hE, W, rfl⟩ := finiteOrbit_descends Y hfin
  let L := algebraicClosure K F
  let j : E →ₐ[K] L := IntermediateField.inclusion (le_algebraicClosure K F E)
  let d : D →ₐ[K] L := e.codRestrict L.toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom e (Algebra.IsAlgebraic.isAlgebraic x))
  have he : Y.act (primeId v ^ n) (Y.change j W) = Y.change d Z := by
    apply Y.change_injective L.val
    rw [Y.change_act, ← Y.change_comp, ← Y.change_comp]
    exact h
  let : Algebra D L := d.toRingHom.toAlgebra
  let : Algebra D ℂ := i.toRingHom.toAlgebra
  have : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq fun x => (d.commutes x).symm
  have : IsScalarTower K D ℂ := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsAlgebraic D L := Algebra.IsAlgebraic.tower_top (K := K) D
  let t : L →ₐ[D] ℂ := IsAlgClosed.lift
  let k := t.restrictScalars K
  have hk : k.comp d = i := AlgHom.ext fun x => t.commutes x
  have ht : Y.change k (Y.change j W) ∈ Y.tower (Y.change i Z) v := by
    refine ⟨n, ?_⟩
    rw [← Y.change_act, he, ← Y.change_comp, hk]
  filter_upwards [Y.eventually_act_eq (S := S) ht] with b hb
  rw [← Y.change_act, (Y.change_injective k).eq_iff, ← Y.change_act,
    (Y.change_injective j).eq_iff] at hb
  rw [← Y.change_act, hb]

variable {O : Type} [CommRing O] {g : Spec (CommRingCat.of O) ⟶ Base K}
  {z : Spec (CommRingCat.of O) ⟶ pullback Y.π g}

omit [Algebra K ℂ] [IsProper Y.π] in
private lemma baseEnd_pow (Y : Model K) (g : Spec (CommRingCat.of O) ⟶ Base K)
    (a : Id K) (n : ℕ) : End.of (Y.baseEnd g a) ^ n = Y.baseEnd g (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, End.one_def, pow_zero, Y.baseEnd_one]
  | succ n ih => rw [pow_succ', End.mul_def, ih, pow_succ, Y.baseEnd_mul]

/-- Arbitrary extensions of the local field are allowed as test fields.
The map to the second factor of the pullback is unchanged by every ideal. -/
theorem eventually_fix_inverse_of_tower {A : Type} [Field A] [Algebra O A]
    {e : D →+* A} (hzZ : sp (algebraMap O A) ≫ z ≫ pullback.fst Y.π g = sp e ≫ Z.val)
    (hr : 0 < r) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
    {F : Type} [Field F] (t : A →+* F) (Q : Spec (CommRingCat.of F) ⟶ pullback Y.π g)
    (n : ℕ) (hn : Q ≫ End.of (Y.baseEnd g (primeId v ^ r)) ^ n = sp t ≫ sp (algebraMap O A) ≫ z) :
    ∀ᶠ b : S in Y.towerFilter (Y.change i Z) v S, Q ≫ Y.baseEnd g b.val = Q := by
  have hZ : Y.act (primeId v ^ r) Z = Z := by
    have := Flat.epi_of_flat_of_surjective (sp e)
    apply Subtype.ext
    change Z.val ≫ Y.ψ (primeId v ^ r) = Z.val
    rw [← cancel_epi (sp e), ← Category.assoc, ← hzZ, Category.assoc, Category.assoc,
      ← Y.baseEnd_fst, ← Category.assoc z, hzf]
  let : Algebra K F := ((t.comp e).comp (algebraMap K D)).toAlgebra
  let d : D →ₐ[K] F := ⟨t.comp e, fun _ => rfl⟩
  have he : (Q ≫ pullback.fst Y.π g) ≫ Y.ψ (primeId v ^ (r * n)) = (Y.change d Z).val := by
    change _ = sp (t.comp e) ≫ Z.val
    rw [pow_mul, Category.assoc, ← Y.baseEnd_fst, ← baseEnd_pow, ← Category.assoc,
      hn, Category.assoc, Category.assoc, hzZ, sp_comp, Category.assoc]
  have hπ : (Q ≫ pullback.fst Y.π g) ≫ Y.π = genericMap K F := by
    rw [← (Y.change d Z).property, ← he, Category.assoc (Q ≫ _), Y.over]
  let W : Y.Pt F := ⟨_, hπ⟩
  have hw : Y.act (primeId v ^ (r * n)) W = Y.change d Z := Subtype.ext he
  filter_upwards [eventually_act_of_tower_inverse (S := S) i d hw hr hZ] with b hb
  apply pullback.hom_ext
  · rw [Category.assoc, Y.baseEnd_fst, ← Category.assoc]
    exact congrArg Subtype.val hb
  · rw [Category.assoc, Y.baseEnd_snd]

section Padic
variable {p : ℕ} [Fact p.Prime] {g : Spec (CommRingCat.of ℤ_[p]) ⟶ Base K}
  {z : Spec (CommRingCat.of ℤ_[p]) ⟶ pullback Y.π g} {y : ↥(pullback Y.π g)}
  {ι : D →+* ℚ_[p]}

/-- Density of the inverse primes upgrades pointwise stabilization on the
tower to convergence on every jet at the generic section. -/
theorem jets_of_towerFilter [IsReduced (pullback Y.π g)]
    [IsDominant (Y.baseEnd g (primeId v ^ r))]
    (hv : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩) (hn : norm v = p) (hr : 0 < r)
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
    (hzZ : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ Z.val)
    (hy : z (closedPoint ℤ_[p]) = y)
    (he : EtaleAt (loop (Y.baseEnd g (primeId v ^ r)) y (fixed_reduction hzf hy))
      (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal)))
    (hU : ∀ b : S, Y.baseEnd g b.val y = y) :
    JetsTendstoId (sectionPrime z y hy) (Y.towerFilter (Y.change i Z) v S)
      (fun b => loop (Y.baseEnd g b.val) y (hU b)) := by
  have := isFinite_prime_return (Y := Y) (j := 𝟙 (pullback Y.π g)) (r := r)
    (f := Y.baseEnd g (primeId v ^ r)) hv (by rw [Category.comp_id, Category.id_comp])
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π g)
  have hc : Nat.card (ResidueField ℤ_[p]) = norm v ^ 1 := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod, hn, pow_one]
  have hred := baseEnd_reduces_of_closedPoint Y v g hv PadicInt.maximalIdeal_eq_span_p hc (one_dvd r)
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hp' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hq : 1 < norm v := hn.symm ▸ (Fact.out : p.Prime).one_lt
  refine hred.inverse_jets hp hp' (one_lt_pow₀ hq hr.ne') hz hzf hy (fixed_reduction hzf hy)
    he hd hU (eventually_loop_of_fixing_inverse ℚ_[p] hz hy hred.over (fixed_reduction hzf hy) hU ?_)
  intro F _ t Q _ n h
  exact eventually_fix_inverse_of_tower i hzZ hr hzf t Q n h

end Padic

#print axioms eventually_act_of_tower_inverse
#print axioms eventually_fix_inverse_of_tower
#print axioms jets_of_towerFilter
end TorsionFields.Geometry.Model
