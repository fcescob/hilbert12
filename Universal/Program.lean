import Universal.Survey
import Universal.Quotient

/-! Project using prime-generated tables for the *input* quotient G, without
constructing any extension as part of the formula. -/
noncomputable section
namespace TorsionFields.Ground
open Hilbert12 Finset
open scoped Classical TorsionFields.Ray

variable {k M n : ℕ} [NeZero M] [NeZero n] {a : Fin k → Block k}
  {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {A : Budget.Data x} {m : Modulus K} (q : RayClass m →* G) (hq : Function.Surjective q)

omit [NeZero M] in
lemma lookup_recode (s : Survey A m M a) (u : G ≃* H) (g : G)
    (f : Entry G M a → ℂ) (h : Entry H M a → ℂ) (he : ∀ r, f r = h (recode u M a r)) :
    lookup (s.image q) g f = lookup (s.image (u.toMonoidHom.comp q)) (u g) h := by
  rw [← image_recode s q u]
  let t := recode u M a
  let e := (s.image q).equivMapOfInjective t.toMonoidHom t.injective
  refine Finset.expect_equiv e.toEquiv ?_ (fun r _ => he r.val)
  intro r
  simp only [mem_filter,mem_univ,true_and]
  exact u.injective.eq_iff.symm

omit [NeZero n] in
lemma compute_recode (p : Plan A m n) (u : G ≃* H) (g : G) (X z : ℂ) :
    compute (tables q p) X z g = compute (tables (u.toMonoidHom.comp q) p) X z (u g) := by
  refine congrArg₂ (· + ·) (lookup_recode q _ u g _ _ (fun _ => rfl)) ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  exact lookup_recode q _ u g _ _ (fun _ => rfl)

omit [Finite G] in
lemma surveyed_table (hx : ‖algebraMap K ℂ x‖ < 1) (p : Plan A m n) :
    tables ((Ray.identify q hq).toMonoidHom.comp q) p = table x hx (Ray.target q) n := by
  have he : (Ray.identify q hq).toMonoidHom.comp q = Ray.label (Ray.quotient_le m q.ker) :=
    MonoidHom.ext (Ray.identify_apply q hq)
  rw [he]
  funext k hk a
  exact image_actual (p k hk a) hx _ (block_dvd n a)

include hq in
omit [Finite G] in
/-- Every solution of a row's tests is unique; no choice of splitting prime or
of an embedding of the residue algebra is part of the prescription. -/
theorem Survey.unique (s : Survey A m M a) (hx : ‖algebraMap K ℂ x‖ < 1)
    (hd : ∀ i, (a i).m ∣ M) (P : PrimeTo s.b) (hp : P ∈ s.primes) :
    ∃! r : Entry G M a, RowAt A q s.divides P r := by
  let u := Ray.identify q hq
  have he : u.toMonoidHom.comp q = Ray.label (Ray.quotient_le m q.ker) :=
    MonoidHom.ext (Ray.identify_apply q hq)
  obtain ⟨v,hv,hu⟩ := (generated_rows hx (Ray.quotient_le m q.ker) s.exclusion hd s.real_part
    s.finite_part s.divides s.primes s.prime s.generate).1 P hp
  rw [← he] at hv hu
  obtain ⟨r,rfl⟩ := (recode u M a).surjective v
  exact ⟨r,(row_recode s q u P r).mp hv,fun t ht => (recode u M a).injective
    (hu _ ((row_recode s q u P t).mpr ht))⟩

/-- A trace computed from a ground-only plan is independent of every survey choice. -/
theorem trace_from_primes (hx : ‖algebraMap K ℂ x‖ < 1) (p : Plan A m n) (g : G)
    {z : ℂ} (hz : z^n = 1) :
    compute (tables q p) (algebraMap K ℂ x) z g =
      projected (Ray.target q) (F (algebraMap K ℂ x) z) (Ray.identify q hq g) := by
  rw [compute_recode q p (Ray.identify q hq),surveyed_table q hq hx,compute_correct _ _ _ hz]

theorem mean_from_primes (hx : ‖algebraMap K ℂ x‖ < 1) (p : Plan A m n) (g : G) :
    computeMean (tables q p) (algebraMap K ℂ x) g =
      projected (Ray.target q) (primitiveMean (algebraMap K ℂ x) n) (Ray.identify q hq g) := by
  rw [← computeMean_correct x hx _ n,← surveyed_table q hq hx p,computeMean,computeMean]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => compute_recode q p (Ray.identify q hq) g _ _)

end TorsionFields.Ground
