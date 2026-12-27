import Research.Geometry.PointFiber

/-! Simultaneous returns remove the whole finite conductor. The exponent of
one narrow ray class group thus controls terminal points on every proper
model, independently of their fields of definition. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 AlgebraicGeometry IntermediateField NumberField
open scoped Classical nonZeroDivisors TorsionFields.Ray

variable (K : Type) [Field K] [NumberField K]

def narrowModulus : Modulus K := ⟨⊤, top_ne_bot, Finset.univ⟩

def narrowExponent : ℕ := Monoid.exponent (RayClass (narrowModulus K))

theorem narrowExponent_pos : 0 < narrowExponent K :=
  Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := RayClass (narrowModulus K)))

namespace Model
variable {K} [Algebra K ℂ] (Y : Model K)

def Terminal (P : Y.Pt ℂ) : Prop := Y.Defined P ∧ Y.FiniteOrbit P ∧ ∀ v, Y.Returns P v

variable {P : Y.Pt ℂ}

lemma terminal_act (h : Y.Terminal P) (a : Id K) : Y.Terminal (Y.act a P) :=
  ⟨Y.defined_act h.1 a, Y.finiteOrbit_act h.2.1 a, fun v => Y.returns_act (h.2.2 v) a⟩

variable [IsProper Y.π]

/-- The field bound is a consequence of terminality, not a hypothesis. -/
theorem terminal_pointField_le (h : Y.Terminal P) : Y.pointField P ≤ ray (narrowModulus K) := by
  have ha := Y.finiteOrbit_abelian P h.1 h.2.1
  have ht : IsFiniteAbelian K (Y.pointField P) :=
    ⟨(Y.defined_iff P).mp h.1, ha.toIsGalois, fun _ _ => mul_comm' _ _⟩
  obtain ⟨f, hf, _⟩ := (cft K).existsUnique_signedConductor _ ht
  refine (hf _).mpr ⟨?_, Finset.subset_univ _⟩
  suffices f.finite = ⊤ by rw [this]; exact le_top
  by_contra hne
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal f.finite hne
  let v : Place K := ⟨J, hJ.isPrime, ne_bot_of_le_ne_bot f.finite_ne_bot hle⟩
  exact Y.conductor_avoids_return h.1 h.2.1 hf (h.2.2 v) hle

/-- Every ideal acts trivially after raising it to any multiple of the
narrow class exponent, simultaneously on all terminal points. -/
theorem terminal_act_pow (h : Y.Terminal P) (a : Id K) {n : ℕ} (hn : narrowExponent K ∣ n) :
    Y.act (a ^ n) P = P := by
  let E := Y.pointField P
  have : FiniteDimensional K E := (Y.defined_iff P).mp h.1
  have : IsAbelianGalois K E := Y.finiteOrbit_abelian P h.1 h.2.1
  have hle : E ≤ ray (narrowModulus K) := Y.terminal_pointField_le h
  obtain ⟨Q, hQ⟩ := Y.descends_pointField P
  have hr (v : Place K) (_ : ¬(narrowModulus K).finite ≤ v.asIdeal) : Y.Returns Q v := by
    apply (Y.returns_change E.val Q v).mp
    rw [hQ]
    exact h.2.2 v
  let u : PrimeTo (narrowModulus K) := ⟨a.val, nonZeroDivisors.coe_ne_zero a, sup_top_eq _⟩
  have he : idealClass (narrowModulus K) (u ^ n) = 1 := by
    rw [map_pow]
    exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hn _
  rw [← hQ, ← Y.change_act, show a ^ n = awayId (u ^ n) from rfl,
    Y.act_away E hle Q hr, he, map_one, Y.change_one]

/-- One prime suffices: terminal points lie in a single fixed locus whose
special fiber at that prime is finite by the Frobenius test. -/
theorem finite_terminal : {P : Y.Pt ℂ | Y.Terminal P}.Finite := by
  obtain ⟨p, hp, hprime⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let v : Place K := ⟨p, hprime, hp⟩
  exact (Y.finite_return_points v (narrowExponent_pos K)).subset fun _ h =>
    Y.terminal_act_pow h (primeId v) dvd_rfl

theorem finiteOrbit_reaches_terminal (h : Y.FiniteOrbit P) : ∃ a : Id K, Y.Terminal (Y.act a P) := by
  have hd := Y.defined_of_finiteOrbit h
  obtain ⟨B, hB⟩ := Y.tail_ideal hd h
  refine ⟨B, Y.defined_act hd B, Y.finiteOrbit_act h B, fun v => ?_⟩
  exact hB B ⊤ (dvd_mul_right _ _) v (fun hv => v.isPrime.ne_top (top_unique hv))

/-- The same product works for every positive common power of the operators. -/
theorem finiteOrbit_reaches_terminal_pow (h : Y.FiniteOrbit P) :
    ∃ a : Id K, ∀ n : ℕ, 0 < n → Y.Terminal (Y.act (a ^ n) P) := by
  obtain ⟨a, ha⟩ := Y.finiteOrbit_reaches_terminal h
  refine ⟨a, fun n hn => ?_⟩
  obtain ⟨b, hb⟩ := dvd_pow_self a hn.ne'
  rw [hb, Y.act_mul]
  exact Y.terminal_act ha b

#print axioms terminal_pointField_le
#print axioms terminal_act_pow
#print axioms finite_terminal
#print axioms finiteOrbit_reaches_terminal
#print axioms finiteOrbit_reaches_terminal_pow

end Model
end TorsionFields.Geometry
