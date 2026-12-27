import Research.Geometry.LocalAction
import Research.Geometry.PrincipalWeights
import Research.Geometry.ConductorPowerCharacters

/-! Return towers and uniform conductor support. Finiteness of the level is
geometric. Ramification at primes off the specified support is excluded by
return, without taking any fixed ramification-depth hypothesis. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 NyllBridge Filter AlgebraicGeometry IntermediateField NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {P Q : Y.Pt ℂ} {v : Place K} {m : Modulus K}

def tower (P : Y.Pt ℂ) (v : Place K) : Set (Y.Pt ℂ) :=
  {Q | ∃ n : ℕ, Y.act (primeId v ^ n) Q = P}

def UnramifiedTower (P : Y.Pt ℂ) (v : Place K) (m : Modulus K) : Prop :=
  ∀ Q ∈ Y.tower P v, ∀ w : Place K, ¬ m.finite ≤ w.asIdeal → Y.Returns Q w

lemma tower_root (P : Y.Pt ℂ) (v : Place K) : P ∈ Y.tower P v := ⟨0,by rw [pow_zero,Y.act_one]⟩

lemma mapsTo_tower {a : Id K} (ha : Y.act a P = P) : Set.MapsTo (Y.act a) (Y.tower P v) (Y.tower P v) := by
  rintro Q ⟨n,hn⟩
  exact ⟨n,by rw [Y.act_comm,hn,ha]⟩

variable [IsProper Y.π]

theorem finiteOrbit_of_tower (hp : Y.FiniteOrbit P) (h : Q ∈ Y.tower P v) : Y.FiniteOrbit Q := by
  obtain ⟨n,rfl⟩ := h
  exact (Y.finiteOrbit_act_iff _ _).mp hp

theorem finite_inverse_level (P : Y.Pt ℂ) (v : Place K) (n : ℕ) :
    {Q | Y.act (primeId v ^ n) Q = P}.Finite := Y.finite_act_fiber _ P

/-- The good or bad dichotomy concerns a whole tower, not its individual levels. -/
theorem tower_returns_iff {w : Place K} (a : Id K) (ha : Y.act a P = P)
    (hdiv : ∃ e : ℕ, 0 < e ∧ a = primeId w ^ e) :
    (∀ Q ∈ Y.tower P v, Y.Returns Q w) ↔ Set.InjOn (Y.act a) (Y.tower P v) := by
  obtain ⟨e,he,rfl⟩ := hdiv
  constructor
  · intro h x hx y hy heq
    obtain ⟨b,hb,hxb⟩ := h x hx
    obtain ⟨c,hc,hyc⟩ := h y hy
    have hpow (z : Y.Pt ℂ) (k : ℕ) (hk : Y.act (primeId w^k) z = z) (n : ℕ) :
        Y.act (primeId w^(k*n)) z = z := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ,pow_add,Y.act_mul,ih,hk]
    have hle : e ≤ b * (c*e) := le_trans (Nat.le_mul_of_pos_left e hc)
      (Nat.le_mul_of_pos_left _ hb)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    have hx' := hpow x b hxb (c*e)
    have hy' := hpow y c hyc (b*e)
    rw [mul_left_comm c b,hd,pow_add,Y.act_mul] at hy'
    rw [hd,pow_add,Y.act_mul,heq] at hx'
    exact hx'.symm.trans hy'
  · rintro h Q ⟨n,hn⟩
    let T := Y.act (primeId v ^ n) ⁻¹' {P}
    let : Fintype T := (Y.finite_act_fiber _ _).fintype
    let f : T → T := fun X => ⟨Y.act (primeId w ^ e) X.val,by
      change Y.act (primeId v ^ n) (Y.act _ X.val) = P
      rw [Y.act_comm,show Y.act (primeId v ^ n) X.val = P from X.property,ha]⟩
    have hi : Function.Injective f := fun X Z h' =>
      Subtype.ext (h ⟨n,X.property⟩ ⟨n,Z.property⟩ (congrArg Subtype.val h'))
    obtain ⟨k,hk,hk'⟩ := hi.mem_periodicPts (⟨Q,hn⟩ : T)
    have hf (i : ℕ) : (f^[i] ⟨Q,hn⟩).val = Y.act (primeId w ^ (e*i)) Q := by
      induction i with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply',Nat.mul_succ,pow_add,Y.act_mul,← ih]
    exact ⟨e*k,Nat.mul_pos he hk,(hf k).symm.trans (congrArg Subtype.val hk')⟩

/-- The modulus for an individual point can be chosen with support contained
in the fixed exceptional list, even if its depth grows. -/
theorem conductor_in_support (h : Y.FiniteOrbit P)
    (hret : ∀ w : Place K, ¬m.finite ≤ w.asIdeal → Y.Returns P w)
    (hs : m.realPlaces = Finset.univ) :
    ∃ n : Modulus K, (finiteExponents n).support ⊆ (finiteExponents m).support ∧
      n.realPlaces ⊆ m.realPlaces ∧ Y.pointField P ≤ ray n := by
  have hd := Y.defined_of_finiteOrbit h
  have hA := Y.finiteOrbit_abelian P hd h
  have hf : IsFiniteAbelian K (Y.pointField P) :=
    ⟨(Y.defined_iff _).mp hd,hA.toIsGalois,fun _ _ => mul_comm' _ _⟩
  obtain ⟨n,hn,_⟩ := (cft K).existsUnique_signedConductor _ hf
  refine ⟨n,fun w hw => ?_,by rw [hs]; exact Finset.subset_univ _,(hn n).mpr n.divides_reflexive⟩
  rw [mem_finiteExponents_support,Ideal.dvd_iff_le] at hw ⊢
  exact by_contra fun hm => Y.conductor_avoids_return hd h hn (hret w hm) hw

#print axioms tower_returns_iff
#print axioms conductor_in_support
end TorsionFields.Geometry.Model
