import Research.Geometry.TowerFilter

/-! A common support for an inverse tower, avoiding a prescribed return
operator. The conductor controls the center; only the exceptional *places*,
not the conductors of all the inverse points, enter the enlargement. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 NumberField Filter AlgebraicGeometry IntermediateField
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {P : Y.Pt ℂ} {v : Place K} {a : Id K} {m : Modulus K}
  {D : Type} [Field D] [Algebra K D] {Z : Y.Pt D} {i : D →ₐ[K] ℂ}

lemma containsRay_of_change (hZ : Y.change i Z = P) (h : ContainsRay (Y.returnSubmonoid P) m) :
    ContainsRay (Y.returnSubmonoid Z) m := by
  rwa [← Y.returnSubmonoid_change Z i,hZ]

variable [IsProper Y.π]

/-- The exponent may vary with the place, but the exceptional set is
independent of the inverse point. -/
theorem eventually_tower_returns_iff :
    (∀ᶠ w in cofinite, ∀ Q ∈ Y.tower P v, Y.Returns Q w) ↔
      ∀ᶠ w in cofinite, ∃ e : ℕ, 0 < e ∧ Y.act (primeId w ^ e) P = P ∧
        Set.InjOn (Y.act (primeId w ^ e)) (Y.tower P v) := by
  refine eventually_congr (Eventually.of_forall fun w => ?_)
  constructor
  · intro h
    obtain ⟨e,he,hfix⟩ := h P (Y.tower_root P v)
    exact ⟨e,he,hfix,(Y.tower_returns_iff _ hfix ⟨e,he,rfl⟩).mp h⟩
  · rintro ⟨e,he,hfix,hinj⟩
    exact (Y.tower_returns_iff _ hfix ⟨e,he,rfl⟩).mpr hinj

/-- A prime factor need not itself fix the center. Its finite-orbit tail
can be removed by the complementary factor, and injectivity then passes
from a power of the operator to a returning power of the prime. -/
theorem tower_returns_of_dvd (ho : Y.FiniteOrbit P) (ha : Y.act a P = P)
    (hi : Set.InjOn (Y.act a) (Y.tower P v)) {w : Place K} (hw : a.val ≤ w.asIdeal) :
    ∀ Q ∈ Y.tower P v, Y.Returns Q w := by
  obtain ⟨b,hb⟩ := Ideal.dvd_iff_le.mpr hw
  have hb₀ : b ≠ 0 := right_ne_zero_of_mul (hb ▸ nonZeroDivisors.coe_ne_zero a)
  let d : Id K := ⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb₀⟩
  have he : a = primeId w * d := Subtype.ext hb
  obtain ⟨n,hn⟩ := Y.finiteOrbit_tail ho w
  have hret := Y.returns_act hn (d ^ n)
  have hfix : Y.act (a ^ n) P = P := (Y.returnSubmonoid P).pow_mem ha n
  rw [← Y.act_mul,← mul_pow,← he,hfix] at hret
  obtain ⟨e,hepos,hefix⟩ := hret
  apply (Y.tower_returns_iff _ hefix ⟨e,hepos,rfl⟩).mpr
  have hinj (k : ℕ) : Set.InjOn (Y.act (a ^ k)) (Y.tower P v) := by
    induction k with
    | zero =>
      intro x _ y _ h
      simpa only [pow_zero,Y.act_one] using h
    | succ k ih =>
      intro x hx y hy h
      rw [pow_succ',Y.act_mul,Y.act_mul] at h
      exact hi hx hy (ih (Y.mapsTo_tower ha hx) (Y.mapsTo_tower ha hy) h)
  intro x hx y hy h
  apply hinj e hx hy
  rw [he,mul_pow,Y.act_mul,Y.act_mul,h]

/-- The ray kernel fixes the center once it returns away from the level
and its point field is contained in the ray field. -/
theorem containsRay_of_pointField_le (ho : Y.FiniteOrbit P) (hle : Y.pointField P ≤ ray m)
    (hr : ∀ w : Place K, ¬ m.finite ≤ w.asIdeal → Y.Returns P w) :
    ContainsRay (Y.returnSubmonoid P) m := by
  have hd := Y.defined_of_finiteOrbit ho
  have := (Y.defined_iff _).mp hd
  have := Y.finiteOrbit_abelian P hd ho
  obtain ⟨Q,hQ⟩ := Y.descends_pointField P
  have hr' (w : Place K) (hw : ¬ m.finite ≤ w.asIdeal) : Y.Returns Q w := by
    apply (Y.returns_change (Y.pointField P).val Q w).mp
    rw [hQ]
    exact hr w hw
  intro u hu
  rw [Y.mem_returnSubmonoid,← hQ,← Y.change_act,Y.act_away _ hle Q hr',hu,map_one,Y.change_one]

variable {p : ℕ} [Fact p.Prime]

/-- Enlarge the exact signed conductor by the exceptional primes and the
whole rational block at `p`. No prime dividing `a` enters this modulus. -/
theorem exists_tower_modulus (ho : Y.FiniteOrbit P)
    (hr : ∀ᶠ w in cofinite, ∀ Q ∈ Y.tower P v, Y.Returns Q w)
    (ha : Y.act a P = P) (hi : Set.InjOn (Y.act a) (Y.tower P v))
    (hp : ∀ w : Place K, (p : 𝓞 K) ∈ w.asIdeal → ¬ a.val ≤ w.asIdeal) :
    ∃ m : Modulus K, m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧
      a.val ∈ PrimeTo m ∧ Y.UnramifiedTower P v m ∧ ContainsRay (Y.returnSubmonoid P) m := by
  have hd := Y.defined_of_finiteOrbit ho
  have hA := Y.finiteOrbit_abelian P hd ho
  have hf : IsFiniteAbelian K (Y.pointField P) :=
    ⟨(Y.defined_iff _).mp hd,hA.toIsGalois,fun _ _ => mul_comm' _ _⟩
  obtain ⟨f,hf,_⟩ := (cft K).existsUnique_signedConductor _ hf
  have hB := eventually_cofinite.mp hr
  let I := ∏ w ∈ hB.toFinset, w.asIdeal
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ => w.ne_bot
  have hp₀ : Ideal.span {(p : 𝓞 K)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let m : Modulus K := ⟨f.finite * I * Ideal.span {(p : 𝓞 K)},
    mul_ne_zero (mul_ne_zero f.finite_ne_bot hI) hp₀,Finset.univ⟩
  have hu : Y.UnramifiedTower P v m := by
    intro Q hQ w hw
    by_contra hn
    have hb := hB.mem_toFinset.mpr (show ¬ ∀ R ∈ Y.tower P v, Y.Returns R w from fun h => hn (h Q hQ))
    have hle : I ≤ w.asIdeal := Ideal.dvd_iff_le.mp
      (Finset.dvd_prod_of_mem (fun u : Place K => u.asIdeal) hb)
    exact hw (Ideal.mul_le_left.trans (Ideal.mul_le_right.trans hle))
  have hle : Y.pointField P ≤ ray m :=
    (hf m).mpr ⟨Ideal.mul_le_left.trans Ideal.mul_le_left,Finset.subset_univ _⟩
  refine ⟨m,rfl,Ideal.mul_le_right,?_,hu,Y.containsRay_of_pointField_le ho hle
    (hu P (Y.tower_root P v))⟩
  refine mem_primeTo_iff_no_common_maximal.mpr ⟨nonZeroDivisors.coe_ne_zero a,fun J hJ hm hJ' => ?_⟩
  let w : Place K := ⟨J,hJ.isPrime,ne_bot_of_le_ne_bot m.finite_ne_bot hm⟩
  have hw := Y.tower_returns_of_dvd ho ha hi (w := w) hJ'
  rcases w.isPrime.mul_le.mp hm with hm | h
  · rcases w.isPrime.mul_le.mp hm with h | h
    · exact Y.conductor_avoids_return hd ho hf (hw P (Y.tower_root P v)) h
    obtain ⟨u,hu',hdvd⟩ := (w.prime.dvd_finsetProd_iff (fun u : Place K => u.asIdeal)).mp
      (Ideal.dvd_iff_le.mpr h)
    have he : u = w := IsDedekindDomain.HeightOneSpectrum.ext
      (u.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd))
    subst u
    exact (hB.mem_toFinset.mp hu') hw
  · exact hp w ((Ideal.span_singleton_le_iff_mem _).mp h) hJ'

/-- The version for a tower test based at a coefficient-field point. -/
theorem exists_tower_modulus_of_change (hZ : Y.change i Z = P) (hv : Y.act (primeId v) P = P)
    (hr : ∀ᶠ w in cofinite, ∃ e : ℕ, 0 < e ∧ Y.act (primeId w ^ e) P = P ∧
      Set.InjOn (Y.act (primeId w ^ e)) (Y.tower P v))
    (a : Y.returnSubmonoid Z) (hi : Set.InjOn (Y.act a.val) (Y.tower P v))
    (hp : ∀ w : Place K, (p : 𝓞 K) ∈ w.asIdeal → ¬ a.val.val ≤ w.asIdeal) :
    ∃ m : Modulus K, m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧
      a.val.val ∈ PrimeTo m ∧ Y.UnramifiedTower P v m ∧ ContainsRay (Y.returnSubmonoid Z) m := by
  have ho : Y.FiniteOrbit P := Y.finiteOrbit_of_returns (v := v) ⟨1,one_pos,by rwa [pow_one]⟩
  have ha : Y.act a.val P = P := by
    rw [← hZ,← Y.change_act,show Y.act a.val Z = Z from a.property]
  obtain ⟨m,hs,hl,haway,hu,hc⟩ := Y.exists_tower_modulus ho
    (Y.eventually_tower_returns_iff.mpr hr) ha hi hp
  exact ⟨m,hs,hl,haway,hu,Y.containsRay_of_change hZ hc⟩

#print axioms eventually_tower_returns_iff
#print axioms tower_returns_of_dvd
#print axioms containsRay_of_pointField_le
#print axioms containsRay_of_change
#print axioms exists_tower_modulus
#print axioms exists_tower_modulus_of_change
end TorsionFields.Geometry.Model
