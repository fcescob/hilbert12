import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Compare two charts of the same inverse fiber. In exponent coordinates its first
chart is a prime grid. The other chart contributes a kernel on the square grid;
the comparison of points need not preserve any group law. -/
namespace TorsionFields.Rigidity.PrimeGrid

open Matrix

variable {t : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The eigenframe may only exist over the residue extension `k`. Only the
nonzero eigenvalues are required to lie in the prime field. -/
def Split (A : Matrix ι ι (ZMod t)) (k : Type*) [Field k] [Algebra (ZMod t) k] : Prop :=
  ∃ (C : Matrix ι ι k) (d : ι → ZMod t), IsUnit C ∧ (∀ i, d i ≠ 0) ∧
    A.map (algebraMap (ZMod t) k) * C = C * diagonal (algebraMap (ZMod t) k ∘ d)

variable {A : Matrix ι ι (ZMod t)} {k : Type*} [Field k] [Algebra (ZMod t) k]

/-- Reduce an integral eigenframe, for example after an integral chart change. -/
theorem Split.of_reduction {R : Type*} [CommRing R] (ρ : R →+* k)
    {M C : Matrix ι ι R} {d : ι → R} (hC : IsUnit C) (hdiag : M * C = C * diagonal d)
    (hM : M.map ρ = A.map (algebraMap (ZMod t) k))
    (hd : ∀ i, ∃ a : ZMod t, a ≠ 0 ∧ ρ (d i) = algebraMap (ZMod t) k a) : Split A k := by
  choose u hu he using hd
  refine ⟨C.map ρ, u, hC.map ρ.mapMatrix, hu, ?_⟩
  have h := congrArg ρ.mapMatrix hdiag
  have he' : (fun i => ρ (d i)) = algebraMap (ZMod t) k ∘ u := funext he
  rwa [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, hM, diagonal_map (map_zero ρ), he'] at h

variable [ht : Fact t.Prime]

/-- Fermat's identity on the diagonal descends, even when the frame does not. -/
theorem Split.pow_eq_one (h : Split A k) : A ^ (t - 1) = 1 := by
  obtain ⟨C, d, hC, hd, he⟩ := h
  let φ := algebraMap (ZMod t) k
  have hdiag : (φ ∘ d) ^ (t - 1) = fun _ => 1 := by
    funext i
    rw [Pi.pow_apply, Function.comp_apply, ← map_pow, ZMod.pow_card_sub_one_eq_one (hd i), map_one]
  have hs : SemiconjBy C (diagonal (φ ∘ d)) (A.map φ) := he.symm
  have hp := hs.pow_right (t - 1)
  unfold SemiconjBy at hp
  rw [diagonal_pow, hdiag, diagonal_one, mul_one] at hp
  suffices φ.mapMatrix (A ^ (t - 1)) = φ.mapMatrix 1 from Matrix.map_injective φ.injective this
  rw [map_pow, map_one, RingHom.mapMatrix_apply]
  apply hC.mul_right_cancel
  rw [one_mul, ← hp]

theorem Split.iterate (h : Split A k) (x : ι → ZMod t) : A.mulVec^[t - 1] x = x := by
  change (⇑A.toLin')^[t - 1] x = x
  rw [← Module.End.pow_apply, ← Matrix.toLin'_pow, h.pow_eq_one, Matrix.toLin'_one]
  rfl

/-- A unit coordinate witnesses primitivity, both integrally and on the square grid. -/
def Primitive {R : Type*} [CommRing R] (x : κ → R) : Prop := ∃ i, IsUnit (x i)

theorem Primitive.addOrderOf_eq {m : ℕ} {x : κ → ZMod m} (hx : Primitive x) :
    addOrderOf x = m := by
  obtain ⟨i, hi⟩ := hx
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← Nat.cast_smul_eq_nsmul (ZMod m),
    ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hn
    apply hi.mul_right_cancel
    rw [zero_mul]
    exact congrFun hn i
  · intro hn
    rw [hn, zero_smul]

variable [Fintype κ]

/-- The square-grid points killed by the local matrix. -/
abbrev Kernel (B : Matrix κ κ (ZMod (t ^ 2))) := LinearMap.ker B.mulVecLin

/-- The cyclotomic element `1 + t`, acting on the kernel by scalar multiplication. -/
def inertia (B : Matrix κ κ (ZMod (t ^ 2))) : Kernel B → Kernel B :=
  ((1 + (t : ZMod (t ^ 2))) • ·)

theorem inertia_scalar_pow (t n : ℕ) :
    (1 + (t : ZMod (t ^ 2))) ^ n = 1 + (n : ZMod (t ^ 2)) * t := by
  have hsq : (t : ZMod (t ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, ih, Nat.cast_succ]
    calc
      _ = 1 + ((n : ZMod (t ^ 2)) + 1) * t + n * (t : ZMod (t ^ 2)) ^ 2 := by ring
      _ = _ := by rw [hsq, mul_zero, add_zero]

variable {B : Matrix κ κ (ZMod (t ^ 2))}

/-- The period of a primitive kernel point under this particular inertia element
is exactly `t`, not just a nontrivial divisor of the order of the unit group. -/
theorem inertia_fixed_iff {x : Kernel B} (hx : Primitive x.val) (n : ℕ) :
    (inertia B)^[n] x = x ↔ t ∣ n := by
  unfold inertia
  rw [smul_iterate_apply, inertia_scalar_pow, add_smul, one_smul, add_eq_left,
    ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, Subtype.ext_iff]
  change (n * t) • x.val = 0 ↔ t ∣ n
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx.addOrderOf_eq, sq, Nat.mul_dvd_mul_iff_right ht.out.pos]

theorem inertia_iterate_ne {x : Kernel B} (hx : Primitive x.val) :
    (inertia B)^[t - 1] x ≠ x := by
  rw [Ne, inertia_fixed_iff hx]
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt ht.out.one_lt) (Nat.sub_lt ht.out.pos one_pos)

/-- No equivariant *set* embedding into the first grid can carry a primitive
point of the square-grid kernel. The two chart dimensions may even differ. -/
theorem Split.not_primitive (h : Split A k) (e : Kernel B ↪ (ι → ZMod t))
    (he : Function.Semiconj e (inertia B) A.mulVec) (x : Kernel B) : ¬ Primitive x.val := by
  intro hx
  exact inertia_iterate_ne hx (e.injective (((he.iterate_right (t - 1)) x).trans (h.iterate (e x))))

variable {R : Type*} [CommRing R] {M : Matrix κ κ R}

omit ht in
/-- Reduction of a primitive eigenvector gives a kernel point of full order
whenever the eigenvalue is divisible by the square of the prime. -/
theorem primitive_kernel_of_eigenvector (ρ : R →+* ZMod (t ^ 2))
    {w : κ → R} {b : R} (hw : Primitive w) (he : M *ᵥ w = b • w) (hb : (t : R) ^ 2 ∣ b) :
    ∃ x : Kernel (M.map ρ), Primitive x.val := by
  obtain ⟨i, hi⟩ := hw
  obtain ⟨c, rfl⟩ := hb
  refine ⟨⟨ρ ∘ w, ?_⟩, i, hi.map ρ⟩
  change M.map ρ *ᵥ (ρ ∘ w) = 0
  funext j
  rw [← RingHom.map_mulVec, he, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow,
    map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, zero_mul]
  rfl

variable [IsDomain R] [ValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Normalize a fraction-field eigenvector at a coordinate of maximal absolute
value. That coordinate becomes one and recovers the integral eigenvalue. -/
theorem primitive_eigenvector {a : K}
    (ha : Module.End.HasEigenvalue (M.map (algebraMap R K)).mulVecLin a) :
    ∃ b : R, algebraMap R K b = a ∧ ∃ w : κ → R, Primitive w ∧ M *ᵥ w = b • w := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun l => ValuationRing.valuation R K (v l))
    ⟨i, Finset.mem_univ _⟩
  have hex (l : κ) : ∃ c : R, c • v j = v l := hj l (Finset.mem_univ _)
  choose w hw using hex
  have hnj : v j ≠ 0 := by
    intro h
    apply hi
    rw [← hw i, h, smul_zero]
    rfl
  let f := algebraMap R K
  have hwj : w j = 1 := by
    apply IsFractionRing.injective R K
    apply mul_right_cancel₀ hnj
    rw [map_one, one_mul, ← Algebra.smul_def, hw]
  have hscale : v = v j • (f ∘ w) := by
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, Function.comp_apply]
    exact (hw l).symm.trans (Algebra.smul_def _ _)
  have hh : M.map f *ᵥ v = a • v := hv.apply_eq_smul
  rw [hscale, mulVec_smul, smul_comm a] at hh
  have hM := (smul_right_inj hnj).mp hh
  have hcoord (l : κ) : f ((M *ᵥ w) l) = a * f (w l) := by
    rw [RingHom.map_mulVec, hM]
    rfl
  have hval : f ((M *ᵥ w) j) = a := by rw [hcoord, hwj, map_one, mul_one]
  refine ⟨(M *ᵥ w) j, hval, w, ⟨j, by rw [hwj]; exact isUnit_one⟩, ?_⟩
  funext l
  apply IsFractionRing.injective R K
  change f ((M *ᵥ w) l) = f ((M *ᵥ w) j * w l)
  rw [hcoord, map_mul, hval]

/-- The obstruction over a valuation ring with a square-grid reduction map.
Neither integrality of the eigenvalue nor a primitive eigenframe is assumed. -/
theorem Split.eigenvalue_bound (h : Split A k) (ρ : R →+* ZMod (t ^ 2))
    (e : Kernel (M.map ρ) ↪ (ι → ZMod t)) (he : Function.Semiconj e (inertia (M.map ρ)) A.mulVec)
    {a : K} (ha : Module.End.HasEigenvalue (M.map (algebraMap R K)).mulVecLin a) :
    ∃ b : R, algebraMap R K b = a ∧ ¬ (t : R) ^ 2 ∣ b := by
  obtain ⟨b, hb, w, hw, hw'⟩ := primitive_eigenvector ha
  refine ⟨b, hb, fun hd => ?_⟩
  obtain ⟨x, hx⟩ := primitive_kernel_of_eigenvector ρ hw hw' hd
  exact h.not_primitive e he x hx

/-- At a split place the reduction is canonical, and every rational `t`-adic
eigenvalue is nonzero with valuation zero or one. -/
theorem Split.padic_valuation (h : Split A k) {N : Matrix κ κ ℤ_[t]}
    (e : Kernel (N.map (PadicInt.toZModPow 2)) ↪ (ι → ZMod t))
    (he : Function.Semiconj e (inertia (N.map (PadicInt.toZModPow 2))) A.mulVec)
    {a : ℚ_[t]} (ha : Module.End.HasEigenvalue (N.map (algebraMap ℤ_[t] ℚ_[t])).mulVecLin a) :
    a ≠ 0 ∧ 0 ≤ a.valuation ∧ a.valuation ≤ 1 := by
  obtain ⟨b, rfl, hd⟩ := h.eigenvalue_bound (PadicInt.toZModPow 2) e he ha
  have hb : b ≠ 0 := fun h0 => hd (h0.symm ▸ dvd_zero _)
  have hu : b.valuation < 2 := lt_of_not_ge fun hge => hd (Ideal.mem_span_singleton.mp
    ((PadicInt.mem_span_pow_iff_le_valuation b hb 2).mpr hge))
  change (b : ℚ_[t]) ≠ 0 ∧ 0 ≤ (b : ℚ_[t]).valuation ∧ (b : ℚ_[t]).valuation ≤ 1
  rw [PadicInt.valuation_coe]
  exact ⟨PadicInt.coe_ne_zero.mpr hb, by omega, by omega⟩

end TorsionFields.Rigidity.PrimeGrid
