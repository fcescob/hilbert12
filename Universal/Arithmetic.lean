import Universal.Program
import Universal.Quantitative
import Universal.Main

/-! Sections 7–8. The only presentation supplied by the caller is a finite
quotient of a signed class group of the base. The conditional speed-up of the
prime search is deliberately not used to obtain this result. -/
noncomputable section
namespace TorsionFields.Ray
open Hilbert12 Ground Budget IntermediateField Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {G : Type} [Group G] [Fintype G] {m : Modulus K}
  (q : RayClass m →* G) (hq : Function.Surjective q) (A : Data x)

/-- The arithmetic output at every admissible truncation. All of `Plan`,
`tables`, `compute`, `computeMean` make sense without specifying the extension. -/
structure Arithmetic (q : RayClass m →* G) (hq : Function.Surjective q) (A : Data x) : Prop where
  size : finrank K (target q) = Fintype.card G
  findLevel : ∃ j : ℕ, Ready A m (Fintype.card G) (2^j)
  primes : ∀ n [NeZero n], ∃ p : Plan A m n, Bounded p
  rows : ∀ n [NeZero n] (p : Plan A m n) k hk a, ∀ P ∈ (p k hk a).primes,
    ∃! r : Entry G (modulus n a) a, RowAt A q (p k hk a).divides P r
  replace : ∀ n [NeZero n] (p : Plan A m n) k hk a (I : PrimeTo m),
    ∃ w : List ((p k hk a).primes × Bool), (w.map fun v =>
      let g := q (idealClass m (primeToMap (p k hk a).divides v.1.val))
      if v.2 then g else g⁻¹).prod = q (idealClass m I)
  trace : ∀ n [NeZero n] (p : Plan A m n) (z : ℂ), z^n = 1 → ∀ g,
    compute (tables q p) (algebraMap K ℂ x) z g =
      projected (target q) (F (algebraMap K ℂ x) z) (identify q hq g)
  meanTrace : ∀ n [NeZero n] (p : Plan A m n) g,
    computeMean (tables q p) (algebraMap K ℂ x) g =
      projected (target q) (primitiveMean (algebraMap K ℂ x) n) (identify q hq g)
  covered : ∀ J, Ready A m (Fintype.card G) J → Covered x (target q) J
  mean : ∀ J, Ready A m (Fintype.card G) J → ∀ n [NeZero n], J ≤ n → ∀ p : Plan A m n,
    Output q hq (primitiveMean (algebraMap K ℂ x) n) (computeMean (tables q p) (algebraMap K ℂ x))
  principal : ∀ J, Ready A m (Fintype.card G) J → ∀ n, J ≤ n →
    target q ≤ K⟮F (algebraMap K ℂ x) (TorsionFields.principal n)⟯
  single : ∀ J, Ready A m (Fintype.card G) J → ∀ (n : ℕ) [NeZero n], threshold K J < n →
    ∀ z : ℂ, IsPrimitiveRoot z n → ∀ p : Plan A m n,
      Output q hq (F (algebraMap K ℂ x) z) (compute (tables q p) (algebraMap K ℂ x) z)

omit [Algebra K ℂ] [Fintype G] in
lemma replacement {b : Modulus K} (h : m.Divides b) {S : Finset (PrimeTo b)}
    (hg : Subgroup.closure (idealClass b '' (S : Set _)) = ⊤) (I : PrimeTo m) :
    ∃ w : List (S × Bool), (w.map fun v =>
      let g := q (idealClass m (primeToMap h v.1.val))
      if v.2 then g else g⁻¹).prod = q (idealClass m I) := by
  obtain ⟨g,he⟩ := rayClassMap_surjective h (idealClass m I)
  obtain ⟨w,rfl⟩ := exists_prime_word hg g
  refine ⟨w,?_⟩
  rw [← he,map_list_prod,map_list_prod,List.map_map,List.map_map]
  simp only [Function.comp_def,apply_ite,rayClassMap_idealClass,map_inv]

theorem arithmetic (hx : ‖algebraMap K ℂ x‖ < 1) (hl : target q ≤ signedField x) :
    Arithmetic q hq A := by
  have he : finrank K (target q) = Fintype.card G := (target_degree q hq).trans Nat.card_eq_fintype_card
  have hc (J) (hJ : Ready A m (Fintype.card G) J) : Covered x (target q) J :=
    effective_coverage A hx (quotient_le m q.ker) ((compatible_iff_le _).mpr hl) (by rwa [he])
  have hj {J} (hJ : Ready A m (Fintype.card G) J) : 2 ≤ J := (two_le_R _).trans hJ.order
  refine ⟨he,exists_fits_pow_two A (two_le_R _) (height_pos m _),
    fun n _ => bounded_plan hx A m n,?_,?_,
    fun _ _ p _ hz g => trace_from_primes q hq hx p g hz,
    fun _ _ p => mean_from_primes q hq hx p,hc,?_,?_,?_⟩
  · intro n _ p k hk a P hp
    exact Survey.unique q hq _ hx (block_dvd n a) P hp
  · intro n _ p k hk a I
    exact replacement q _ (p k hk a).generate I
  · intro J hJ n _ hn p
    exact output q hq (mean_trace hx (hj hJ) (hc J hJ) hn) (mean_from_primes q hq hx p)
  · intro J hJ n hn
    exact level_contains hx (hj hJ) (hc J hJ) hn
  · intro J hJ n _ hn z hz p
    exact output q hq (single_trace hx (hj hJ) (hc J hJ) hn hz)
      (fun g => trace_from_primes q hq hx p g hz.pow_eq_one)

#print axioms arithmetic
end TorsionFields.Ray
