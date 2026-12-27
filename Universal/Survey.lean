import Universal.JointDescent
import Universal.RayUnconditional

/-! A certificate contains only base integers, primes and a generating test in
a signed class group of the base. The groups used in the computation can be
any presentation of the prescribed quotient. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField Hilbert12 DivisionFrobenius.Effective
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {A : Budget.Data x} {k n M : ℕ} [NeZero n] [NeZero M] {m : Modulus K}
  {a : Fin k → Block k} {G H : Type} [Group G] [Group H]

structure Survey (A : Budget.Data x) (m : Modulus K) (M : ℕ) (a : Fin k → Block k) where
  e : Fin k → 𝓞 K
  exclusion : ∀ i, Exclusion A (a i) (e i)
  b : Modulus K
  finite_part : b.finite = full m.finite A M e
  real_part : b.realPlaces = Finset.univ
  primes : Finset (PrimeTo b)
  prime : ∀ P ∈ primes, P.val.IsPrime
  generate : Subgroup.closure (idealClass b '' (primes : Set _)) = ⊤

variable (s : Survey A m M a)

omit [NeZero M] in
lemma Survey.divides : m.Divides s.b := divides_full s.real_part s.finite_part

def Survey.image (q : RayClass m →* G) : Subgroup (Entry G M a) :=
  Subgroup.closure {r | ∃ P ∈ s.primes, RowAt A q s.divides P r}

abbrev Plan (A : Budget.Data x) (m : Modulus K) (n : ℕ) :=
  ∀ (k : ℕ) (_ : k ≤ n) (a : Fin k → Block k), Survey A m (modulus n a) a

def tables (q : RayClass m →* G) (p : Plan A m n) : Tables G n :=
  fun k hk a => (p k hk a).image q

def Bounded (p : Plan A m n) : Prop :=
  ∀ k hk a, ∀ P ∈ (p k hk a).primes, P.val.absNorm ≤ Y0 K (p k hk a).b.finite.absNorm

def Short (p : Plan A m n) : Prop :=
  ∀ k hk a, ∀ P ∈ (p k hk a).primes, P.val.absNorm.Prime ∧
    (P.val.absNorm:ℝ) ≤ primeBound m.finite A (modulus n a) k

theorem bounded_plan (hx : ‖algebraMap K ℂ x‖ < 1) (A : Budget.Data x) (m : Modulus K)
    (n : ℕ) [NeZero n] : ∃ p : Plan A m n, Bounded p := by
  have t (k : ℕ) (a : Fin k → Block k) : ∃ s : Survey A m (modulus n a) a,
      ∀ P ∈ s.primes, P.val.absNorm ≤ Y0 K s.b.finite.absNorm := by
    choose e he _ using fun i => exists_exclusion hx A (a i)
    let b : Modulus K := ⟨full m.finite A (modulus n a) e,
      full_ne_bot m.finite_ne_bot A (fun i => (he i).1),Finset.univ⟩
    obtain ⟨S,hS,hg⟩ := exists_small_prime_generators b
    exact ⟨⟨e,he,b,rfl,rfl,S,fun P hP => (hS P hP).1,hg⟩,fun P hP => (hS P hP).2⟩
  choose s hs using t
  exact ⟨fun k _ a => s k a,fun k _ a => hs k a⟩

/-- Change labels and no other columns. -/
def recode (u : G ≃* H) (M : ℕ) (a : Fin k → Block k) : Entry G M a ≃* Entry H M a :=
  u.prodCongr (MulEquiv.refl _)

omit [NeZero M] in
lemma row_recode (q : RayClass m →* G) (u : G ≃* H) (P : PrimeTo s.b) (r : Entry G M a) :
    RowAt A (u.toMonoidHom.comp q) s.divides P (recode u M a r) ↔ RowAt A q s.divides P r := by
  unfold RowAt Row
  apply exists_congr
  intro _
  exact and_congr_left' u.injective.eq_iff

omit [NeZero M] in
lemma image_recode (q : RayClass m →* G) (u : G ≃* H) :
    (s.image q).map (recode u M a).toMonoidHom = s.image (u.toMonoidHom.comp q) := by
  rw [Survey.image,Survey.image,MonoidHom.map_closure]
  congr 1
  ext r
  constructor
  · rintro ⟨r,⟨P,hP,ht⟩,rfl⟩
    exact ⟨P,hP,(row_recode s q u P r).mpr ht⟩
  · rintro ⟨P,hP,ht⟩
    obtain ⟨r,rfl⟩ := (recode u M a).surjective r
    exact ⟨r,⟨P,hP,(row_recode s q u P r).mp ht⟩,rfl⟩

lemma image_actual (hx : ‖algebraMap K ℂ x‖ < 1) {L : IntermediateField K ℂ} [Normal K L]
    (h : L ≤ ray m) (hd : ∀ i, (a i).m ∣ M) :
    s.image (Ray.label h) = (tuple x hx L M a).range :=
  (generated_rows hx h s.exclusion hd s.real_part s.finite_part s.divides s.primes
    s.prime s.generate).2

end TorsionFields.Ground
