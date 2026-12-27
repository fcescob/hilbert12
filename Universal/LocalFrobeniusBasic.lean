import Universal.PhaseOrbit

noncomputable section
open Finset
open Polynomial (X cyclotomic)
open scoped Classical
namespace TorsionFields

variable {k m : ℕ}

namespace Block

/-- `1 + P(x,z)` computed in a ring, with `e = 1/8` supplied separately. -/
def localB (p : Block k) {A : Type*} [CommRing A] (x e z : A) : A :=
  1 + (∑ i, ∑ j, (p.num i j : A) * x ^ i.val * z ^ j.val) * e ^ k

/-- The factor-level test. There is one integer division for each primitive index. -/
def frobD (p : Block k) {A : Type*} [CommRing A] (x e z : A) (Q : ℕ) (a : ZMod p.m) : A :=
  ∏ v : (ZMod p.m)ˣ, p.localB x e (z ^ v.val.val) ^ (Q * (a * v⁻¹.val).val / p.m)

/-- The polynomial to reduce modulo `Φ_m`, computed entirely over the ground residue field. -/
def frobPolynomial (p : Block k) {L : Type*} [Field L] (x : L) (Q : ℕ) (a : ZMod p.m) :
    Polynomial L :=
  p.frobD (Polynomial.C x) (Polynomial.C (8 : L)⁻¹) X Q a

lemma map_localB (p : Block k) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x e z : A) : f (p.localB x e z) = p.localB (f x) (f e) (f z) := by
  simp only [localB, map_add, map_one, map_mul, map_sum, map_pow, map_intCast]

lemma map_frobD (p : Block k) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x e z : A) (Q : ℕ) (a : ZMod p.m) :
    f (p.frobD x e z Q a) = p.frobD (f x) (f e) (f z) Q a := by
  simp only [frobD, map_prod, map_pow, map_localB]

lemma localB_complex (p : Block k) (x z : ℂ) :
    p.localB x 8⁻¹ z = 1 + p.eval x z := by
  rw [localB, eval, div_eq_mul_inv, inv_pow]

private lemma val_nat_mul [NeZero m] (Q : ℕ) (a : ZMod m) :
    ((Q : ZMod m) * a).val = (Q * a.val) % m := by
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- Before reduction, `D` is the exact carry from taking the `Q`th power of `R_a`. -/
theorem frobD_mul_R (p : Block k) {x : ℂ} (hx : ‖x‖ < 1) (Q : ℕ) (a : ZMod p.m) :
    p.frobD x 8⁻¹ (principal p.m) Q a * p.R x 1 (Q * a) = p.R x 1 a ^ Q := by
  simp only [frobD, R, Hilbert12.Circular.R, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [localB_complex, ← arg, ← p.root_pow hx, ← pow_mul, ← pow_add, ← pow_mul,
    mul_assoc, val_nat_mul, Nat.div_add_mod, mul_comm Q]

private lemma pow_val_mul {A : Type*} [CommMonoid A] [NeZero m] {z : A} (hz : z ^ m = 1)
    (a b : ZMod m) : z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ hz
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Rotation of the variable permutes the factors and changes the frequency by `t`. -/
theorem frobD_rotate (p : Block k) {A : Type*} [CommRing A] (x e : A) {z : A}
    (hz : z ^ p.m = 1) (t : (ZMod p.m)ˣ) (Q : ℕ) (a : ZMod p.m) :
    p.frobD x e (z ^ t.val.val) Q a = p.frobD x e z Q (t.val * a) := by
  unfold frobD
  refine Fintype.prod_equiv (Equiv.mulLeft t) _ _ fun v => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul, pow_val_mul hz]
  rw [mul_comm v⁻¹.val, mul_mul_mul_comm t.val a, Units.mul_inv, one_mul]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
  (σ : Gal(ℂ/K))

/-- The unique index of the actual phase, not a phase chosen from residue data. -/
def frobIndex (p : Block k) : ZMod p.m :=
  ((principal_primitive p.m).eq_pow_of_pow_eq_one (p.phase_pow x hx σ)).choose

include hx in
theorem phase_eq_frobIndex (p : Block k) :
    p.phase (algebraMap K ℂ x) σ.toRingEquiv = principal p.m ^ (p.frobIndex x hx σ).val := by
  let h := (principal_primitive p.m).eq_pow_of_pow_eq_one (p.phase_pow x hx σ)
  rw [frobIndex, ZMod.val_natCast, Nat.mod_eq_of_lt h.choose_spec.1, h.choose_spec.2]

end Block

namespace LocalFrobenius

variable {K : Type} [Field K] [Algebra K ℂ] {R F L : Type*} [CommRing R] [IsDomain R]
  [Field F] [Field L] {p : Block k} {x : K} {σ : Gal(ℂ/K)} {Q : ℕ}

/-- A ring of definition in `ℂ` with reduction into an extension of the residue field.
The Frobenius hypothesis is just a congruence on elements of the ring. In particular it
makes no assumption on the phase, or on how `σ` permutes the roots. -/
structure Model (p : Block k) (x : K) (σ : Gal(ℂ/K)) (Q : ℕ)
    (R F : Type*) [CommRing R] [Field F] where
  emb : R →+* ℂ
  inj : Function.Injective emb
  red : R →+* F
  point : R
  eighth : R
  zeta : R
  roots : (ZMod p.m)ˣ → R
  point_spec : emb point = algebraMap K ℂ x
  eighth_spec : emb eighth = 8⁻¹
  zeta_spec : emb zeta = principal p.m
  roots_spec : ∀ v, emb (roots v) = p.root (algebraMap K ℂ x) 1 v
  m_ne : (p.m : F) ≠ 0
  units : ∀ v : (ZMod p.m)ˣ, red (p.localB point eighth (zeta ^ v.val.val)) ≠ 0
  frob : ∀ y z : R, emb z = σ (emb y) → red z = red y ^ Q

namespace Model

variable (M : Model p x σ Q R F)

omit [IsDomain R] in
lemma eighth_red : M.red M.eighth = 8⁻¹ := by
  have h : M.eighth * 8 = 1 := M.inj (by rw [map_mul, M.eighth_spec, map_ofNat, map_one]; norm_num)
  have he := congrArg M.red h
  rw [map_mul, map_ofNat, map_one] at he
  exact eq_inv_of_mul_eq_one_left he

/-- Good reduction preserves exact order, by separability of `X^m - 1`. -/
lemma primitive : IsPrimitiveRoot (M.red M.zeta) p.m := by
  have hz : IsPrimitiveRoot M.zeta p.m :=
    IsPrimitiveRoot.of_map_of_injective (f := M.emb) (by rw [M.zeta_spec]; exact principal_primitive _) M.inj
  have : NeZero (p.m : F) := ⟨M.m_ne⟩
  have h := (hz.isRoot_cyclotomic (NeZero.pos _)).map (f := M.red)
  rwa [Polynomial.map_cyclotomic, Polynomial.isRoot_cyclotomic_iff] at h

include M in
theorem cyc_eq : (cyc p.m σ.toRingEquiv).val = (Q : ZMod p.m) := by
  have h := M.frob M.zeta (M.zeta ^ (cyc p.m σ.toRingEquiv).val.val) (by
    rw [map_pow, M.zeta_spec]
    exact (cyc_spec σ.toRingEquiv (principal_primitive p.m).pow_eq_one).symm)
  rw [map_pow] at h
  apply ZMod.val_injective p.m
  apply M.primitive.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [h]
  apply pow_eq_pow_of_modEq _ M.primitive.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

include M in
theorem Q_unit : IsUnit (Q : ZMod p.m) := M.cyc_eq ▸ (cyc p.m σ.toRingEquiv).isUnit

variable (hx : ‖algebraMap K ℂ x‖ < 1)

private def Rlift (a : ZMod p.m) : R :=
  ∏ v : (ZMod p.m)ˣ, M.roots v ^ (a * v⁻¹.val).val

omit [IsDomain R] in
private lemma Rlift_spec (a : ZMod p.m) : M.emb (M.Rlift a) = p.R (algebraMap K ℂ x) 1 a := by
  simp only [Rlift, map_prod, map_pow, M.roots_spec, Block.R, Hilbert12.Circular.R]

omit [IsDomain R] in
include hx in
private lemma Rlift_ne (a : ZMod p.m) : M.red (M.Rlift a) ≠ 0 := by
  rw [Rlift, map_prod]
  refine prod_ne_zero_iff.mpr fun v _ => ?_
  have h : M.roots v ^ p.m = p.localB M.point M.eighth (M.zeta ^ v.val.val) := by
    apply M.inj
    rw [map_pow, M.roots_spec, p.root_pow hx, p.map_localB, M.point_spec, M.eighth_spec,
      map_pow, M.zeta_spec, p.localB_complex]
    rfl
  have hn := M.units v
  rw [← h, map_pow] at hn
  rw [map_pow]
  exact pow_ne_zero _ (fun he => hn (by rw [he, zero_pow (NeZero.ne p.m)]))

include hx in
theorem at_zeta (a : ZMod p.m) :
    p.frobD (M.red M.point) 8⁻¹ (M.red M.zeta) Q a =
      M.red M.zeta ^ ((Q : ZMod p.m) * a * p.frobIndex x hx σ).val := by
  let b := (Q : ZMod p.m) * a
  let j := p.frobIndex x hx σ
  have hcarry : p.frobD M.point M.eighth M.zeta Q a * M.Rlift b = M.Rlift a ^ Q := by
    apply M.inj
    rw [map_mul, p.map_frobD, M.point_spec, M.eighth_spec, M.zeta_spec, M.Rlift_spec, map_pow,
      M.Rlift_spec]
    exact p.frobD_mul_R hx Q a
  have he := M.frob (M.Rlift a) (M.zeta ^ (b * j).val * M.Rlift b) (by
    rw [map_mul, map_pow, M.zeta_spec, M.Rlift_spec, M.Rlift_spec, p.map_R x hx, M.cyc_eq,
      p.phase_eq_frobIndex x hx, mul_comm b, Block.pow_val_mul (principal_primitive p.m).pow_eq_one])
  rw [← map_pow, ← hcarry, map_mul, map_pow, map_mul, p.map_frobD, M.eighth_red] at he
  exact mul_right_cancel₀ (M.Rlift_ne hx b) he.symm

include hx in
/-- The equality holds on *every* primitive root, including those lying in different
irreducible factors over the ground field. -/
theorem at_primitive (a : ZMod p.m) {z : F} (hz : IsPrimitiveRoot z p.m) :
    p.frobD (M.red M.point) 8⁻¹ z Q a = z ^ ((Q : ZMod p.m) * a * p.frobIndex x hx σ).val := by
  obtain ⟨i, hi, hc, rfl⟩ := M.primitive.isPrimitiveRoot_iff.mp hz
  let t := ZMod.unitOfCoprime i hc
  have ht : t.val.val = i := by rw [show t.val = (i : ZMod p.m) from rfl, ZMod.val_natCast,
    Nat.mod_eq_of_lt hi]
  rw [← ht, p.frobD_rotate _ _ M.primitive.pow_eq_one t, M.at_zeta hx,
    ← Block.pow_val_mul M.primitive.pow_eq_one, mul_left_comm (Q : ZMod p.m) t.val, mul_assoc]

end Model

/-- Equality in the ground cyclotomic algebra can be checked after mapping into any
field containing a primitive root. The product below has no repeated linear factor. -/
theorem mk_eq_iff [NeZero m] (f : L →+* F) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (g h : Polynomial L) :
    AdjoinRoot.mk (cyclotomic m L) g = AdjoinRoot.mk (cyclotomic m L) h ↔
      ∀ z : F, IsPrimitiveRoot z m → (g.map f).eval z = (h.map f).eval z := by
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map' f, Polynomial.map_cyclotomic,
    Polynomial.map_sub]
  constructor
  · intro hd z hz
    rw [← sub_eq_zero, ← Polynomial.eval_sub]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd (hz.isRoot_cyclotomic (NeZero.pos _))
  · intro he
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab =>
      Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α := F)) hab) ?_
    intro z hz
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact he z ((mem_primitiveRoots (NeZero.pos m)).mp hz)

namespace Model

variable (M : Model p x σ Q R F) (hx : ‖algebraMap K ℂ x‖ < 1)
  (f : L →+* F) (x₀ : L) (hpoint : f x₀ = M.red M.point)

include M hx hpoint in
/-- §7.1, in `(O_K/𝔭)[T]/Φ_m` when `L = O_K/𝔭`. -/
theorem in_quotient (a : ZMod p.m) :
    AdjoinRoot.mk (cyclotomic p.m L) (p.frobPolynomial x₀ Q a) =
      AdjoinRoot.root (cyclotomic p.m L) ^ ((Q : ZMod p.m) * a * p.frobIndex x hx σ).val := by
  rw [AdjoinRoot.root, ← map_pow, mk_eq_iff f M.primitive]
  intro z hz
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_X_pow, Polynomial.eval_map]
  change Polynomial.eval₂RingHom f z (p.frobPolynomial x₀ Q a) = _
  unfold Block.frobPolynomial
  rw [p.map_frobD]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    map_inv₀, map_ofNat, hpoint]
  exact M.at_primitive hx a hz

include M hx hpoint in
/-- One computation at `a = Q⁻¹` identifies the index of the actual complex phase. -/
theorem read_index (j : ZMod p.m) :
    AdjoinRoot.mk (cyclotomic p.m L) (p.frobPolynomial x₀ Q (Q : ZMod p.m)⁻¹) =
      AdjoinRoot.root (cyclotomic p.m L) ^ j.val ↔ j = p.frobIndex x hx σ := by
  rw [M.in_quotient hx f x₀ hpoint, ZMod.mul_inv_of_unit _ M.Q_unit, one_mul]
  constructor
  · intro h
    rw [AdjoinRoot.root, ← map_pow, ← map_pow, mk_eq_iff f M.primitive] at h
    specialize h _ M.primitive
    simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_X_pow] at h
    exact ZMod.val_injective _ (M.primitive.pow_inj j.val_lt (ZMod.val_lt _) h.symm)
  · rintro rfl; rfl

end Model
end LocalFrobenius
end TorsionFields
