import Research.Geometry.Terminal
import Research.TowerLifting

/-! Simultaneous returns for a commuting lift of the powered ideal action.
The lift need not be injective, either on its fibers or on the whole orbit. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry Function Rigidity.TowerLifting

variable {K : Type} [Field K] {X : Type*} (T : Id K →* Function.End X)

def PoweredTerminal (x : X) : Prop := ∀ a, ∃ n : ℕ, 0 < n ∧ T (a ^ n) x = x

namespace PoweredTerminal
variable {x b : X}

lemma commute (a c : Id K) : Function.Commute (T a) (T c) := by
  have he : T a * T c = T c * T a := by rw [← map_mul, ← map_mul, mul_comm]
  exact fun z => congrArg (fun f : Function.End X => f z) he

lemma return_iff (a : Id K) : (∃ n : ℕ, 0 < n ∧ T (a ^ n) x = x) ↔ x ∈ periodicPts (T a) := by
  simp only [map_pow]
  rfl

lemma iff_periodic : PoweredTerminal T x ↔ ∀ a, x ∈ periodicPts (T a) :=
  forall_congr' fun a => return_iff T a

lemma iff_prime [NumberField K] : PoweredTerminal T x ↔ ∀ v, x ∈ periodicPts (T (primeId v)) := by
  rw [iff_periodic]
  refine ⟨fun h v => h _, fun h a => Id.induction (P := fun c => x ∈ periodicPts (T c)) a ?_ ?_⟩
  · rw [map_one]
    exact mk_mem_periodicPts Nat.one_pos rfl
  intro c v hc
  obtain ⟨n, hn, hn'⟩ := mem_periodicPts.mp hc
  obtain ⟨k, hk, hk'⟩ := mem_periodicPts.mp (h v)
  rw [map_mul]
  exact mk_mem_periodicPts (Nat.mul_pos hn hk)
    (IsPeriodicPt.comp (commute T c (primeId v)) (hn'.mul_const k) (hk'.const_mul n))

lemma act (h : PoweredTerminal T x) (a : Id K) : PoweredTerminal T (T a x) := by
  rw [iff_periodic] at *
  exact fun c => (commute T a c).semiconj.mapsTo_periodicPts (h c)

/-- A minimal suborbit of a finite joint orbit is mapped onto itself by every
operator. Thus every point in that suborbit returns under every operator. -/
theorem reaches_of_finite_range (hf : (Set.range fun a => T a x).Finite) :
    ∃ a, PoweredTerminal T (T a x) := by
  let O (z : X) := Set.range fun c => T c z
  have mem (z : X) : z ∈ O z := ⟨1, congrArg (fun f : Function.End X => f z) (map_one T)⟩
  have sub {z y : X} (hy : y ∈ O z) : O y ⊆ O z := by
    obtain ⟨a, rfl⟩ := hy
    rintro _ ⟨c, rfl⟩
    exact ⟨c * a, congrArg (fun f : Function.End X => f z) (map_mul T c a)⟩
  obtain ⟨y, hy⟩ := Set.Finite.exists_minimalFor O (O x) hf ⟨x, mem x⟩
  obtain ⟨a, ha⟩ := hy.1
  refine ⟨a, ?_⟩
  rw [show T a x = y from ha, iff_periodic]
  have hfin : (O y).Finite := hf.subset (sub hy.1)
  have : Finite (O y) := hfin
  intro c
  have hc : T c y ∈ O y := ⟨c, rfl⟩
  have hm : Set.MapsTo (T c) (O y) (O y) := fun z hz => sub hz ⟨c, rfl⟩
  have hs : Set.SurjOn (T c) (O y) (O y) := by
    intro z hz
    obtain ⟨d, rfl⟩ := hy.le_of_le (sub hy.1 hc) (sub hc) hz
    exact ⟨T d y, ⟨d, rfl⟩, commute T c d y⟩
  have hi := hm.restrict_inj.mpr ((hfin.surjOn_iff_bijOn_of_mapsTo hm).mp hs).injOn
  have he : Semiconj (Subtype.val : O y → X) (hm.restrict _ _ _) (T c) := fun _ => rfl
  exact he.mapsTo_periodicPts (hi.mem_periodicPts ⟨y, mem y⟩)

/-- One common positive power fixes the entire terminal set, even when the
operators themselves are indexed by an infinite monoid. -/
theorem common_power (hf : {z | PoweredTerminal T z}.Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ a x, PoweredTerminal T x → T (a ^ N) x = x := by
  let B := {z | PoweredTerminal T z}
  let : Fintype B := hf.fintype
  refine ⟨(Fintype.card B).factorial, Nat.factorial_pos _, fun a z hz => ?_⟩
  have hm : Set.MapsTo (T a) B B := fun _ hy => act T hy a
  have hi : Set.InjOn (T a) B := (bijOn_periodicPts (T a)).injOn.mono
    (fun _ hy => (iff_periodic T).mp hy a)
  have he := injective_iff_iterate_factorial_card_eq_id.mp (hm.restrict_inj.mpr hi)
  have hs : Semiconj (Subtype.val : B → X) (hm.restrict _ _ _) (T a) := fun _ => rfl
  rw [map_pow]
  exact ((hs.iterate_right _) ⟨z, hz⟩).symm.trans
    (congrArg Subtype.val (congrFun he ⟨z, hz⟩))

/-- Coprime lifting for a single square propagates returns to all levels
of the inverse tree. The list of auxiliary primes may even be infinite. -/
theorem tree_returns {g : X → X} (hf : ∀ t, (g ⁻¹' {t}).Finite) (S : Set (Place K))
    (hc : ∀ v ∈ S, Function.Commute g (T (primeId v)))
    (hl : ∀ v ∈ S, CoprimeLift g (T (primeId v))) (hb : PoweredTerminal T b)
    (hx : x ∈ Tree g b) : ∀ v ∈ S, ∃ n : ℕ, 0 < n ∧ T (primeId v ^ n) x = x := by
  intro v hv
  exact (return_iff T _).mpr ((hl v hv).tree_subset_periodicPts (hc v hv) hf
    ((iff_periodic T).mp hb _) hx)

/-- The same squares suffice after independently powering the tree operator
and each auxiliary operator. -/
theorem tree_returns_pow {g : X → X} (hf : ∀ t, (g ⁻¹' {t}).Finite) (S : Set (Place K))
    (hc : ∀ v ∈ S, Function.Commute g (T (primeId v)))
    (hl : ∀ v ∈ S, CoprimeLift g (T (primeId v))) (hb : PoweredTerminal T b)
    {j : ℕ} (hx : x ∈ Tree (g^[j]) b) :
    ∀ v ∈ S, ∀ k : ℕ, x ∈ periodicPts (T (primeId v ^ k)) := by
  obtain ⟨d, hd⟩ := hx
  have hg : x ∈ Tree g b := ⟨j * d, by rw [iterate_mul]; exact hd⟩
  intro v hv k
  obtain ⟨n, hn, he⟩ := mem_periodicPts.mp
    ((return_iff T _).mp (tree_returns T hf S hc hl hb hg v hv))
  rw [map_pow]
  exact mk_mem_periodicPts hn (he.iterate k)

end PoweredTerminal

variable [NumberField K] [Algebra K ℂ] (Y : Model K) [IsProper Y.π]

/-- A single return already forces the full joint orbit into a finite fixed locus. -/
theorem Model.terminal_iff_returns {P : Y.Pt ℂ} : Y.Terminal P ↔ ∀ v, Y.Returns P v := by
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  obtain ⟨p, hp, hprime⟩ := Ring.not_isField_iff_exists_prime.mp
    (NumberField.RingOfIntegers.not_isField K)
  let v : Place K := ⟨p, hprime, hp⟩
  refine ⟨Y.defined_of_returns (h v), ?_, h⟩
  obtain ⟨n, hn, he⟩ := h v
  refine (Y.finite_return_points v hn).subset ?_
  rintro _ ⟨a, rfl⟩
  exact (Y.act_comm a _ P).trans (congrArg (Y.act a) he)

namespace PoweredTerminal
variable (q : X → Y.Pt ℂ) {m : ℕ} (hm : 0 < m)
  (hf : ∀ P, (q ⁻¹' {P}).Finite) (hq : ∀ a x, q (T a x) = Y.act (a ^ m) (q x)) {x b : X}

include hm hq in
omit [IsProper Y.π] in
lemma project_return {v : Place K} (h : ∃ n : ℕ, 0 < n ∧ T (primeId v ^ n) x = x) :
    Y.Returns (q x) v := by
  obtain ⟨n, hn, he⟩ := h
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [pow_mul, ← hq, he]

include hm hq in
theorem project (h : PoweredTerminal T x) : Y.Terminal (q x) :=
  Y.terminal_iff_returns.mpr fun _ => project_return T Y q hm hq (h _)

include hf hq in
theorem finite_fiber (a : Id K) (z : X) : (T a ⁻¹' {z}).Finite := by
  refine ((Y.finite_act_fiber (a ^ m) (q z)).preimage' (f := q) (fun P _ => hf P)).subset ?_
  intro t ht
  exact (hq a t).symm.trans (congrArg q (show T a t = z from ht))

include hm hf hq in
theorem finite : {z | PoweredTerminal T z}.Finite :=
  (Y.finite_terminal.preimage' (f := q) (fun P _ => hf P)).subset
    fun _ h => project T Y q hm hq h

include hf hq in
omit [IsProper Y.π] in
theorem reaches (h : Y.FiniteOrbit (q x)) : ∃ a, PoweredTerminal T (T a x) := by
  apply reaches_of_finite_range
  refine (Set.Finite.preimage' (f := q) h (fun P _ => hf P)).subset ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨a ^ m, (hq a x).symm⟩

include hm hf hq in
/-- The finite-orbit locus upstairs is the union of the basins of a finite
set of terminal points. Passing to any common positive power does not change it. -/
theorem finite_basin_cover : ∃ B : Set X, B.Finite ∧ (∀ b, b ∈ B ↔ PoweredTerminal T b) ∧
    ∀ N : ℕ, 0 < N → ∀ x, Y.FiniteOrbit (q x) ↔ ∃ a, T (a ^ N) x ∈ B := by
  refine ⟨_, finite T Y q hm hf hq, fun _ => Iff.rfl, fun N hN z => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := reaches T Y q hf hq h
    obtain ⟨c, hc⟩ := dvd_pow_self a hN.ne'
    refine ⟨a, ?_⟩
    rw [hc, mul_comm, map_mul]
    exact act T ha c
  · rintro ⟨a, ha⟩
    have ho := (project T Y q hm hq ha).2.1
    rw [hq] at ho
    exact (Y.finiteOrbit_act_iff _ _).mp ho

include hm hq in
omit [IsProper Y.π] in
theorem project_tree_returns {g : X → X} (hg : ∀ t, (g ⁻¹' {t}).Finite) (S : Set (Place K))
    (hc : ∀ v ∈ S, Function.Commute g (T (primeId v)))
    (hl : ∀ v ∈ S, CoprimeLift g (T (primeId v))) (hb : PoweredTerminal T b)
    (hx : x ∈ Tree g b) : ∀ v ∈ S, Y.Returns (q x) v :=
  fun _ hv => project_return T Y q hm hq (tree_returns T hg S hc hl hb hx _ hv)

include hm hf hq in
/-- For an ideal operator no additional finiteness or commutation assumption
is needed. The square for each auxiliary prime gives all its powers too. -/
theorem ideal_tree_returns (a : Id K) (S : Set (Place K))
    (hl : ∀ v ∈ S, CoprimeLift (T a) (T (primeId v))) (hb : PoweredTerminal T b)
    (hx : x ∈ Tree (T a) b) : ∀ v ∈ S, Y.Returns (q x) v :=
  project_tree_returns T Y q hm hq (finite_fiber T Y q hf hq a) S
    (fun _ _ => commute T _ _) hl hb hx

#print axioms iff_prime
#print axioms common_power
#print axioms project
#print axioms finite
#print axioms reaches
#print axioms finite_basin_cover
#print axioms tree_returns
#print axioms tree_returns_pow
#print axioms project_tree_returns
#print axioms ideal_tree_returns

end PoweredTerminal
end TorsionFields.Geometry
