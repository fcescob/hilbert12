import Universal.Joint
import Universal.Fibre

/-! Section 7.3. The finite prescription only requires a subgroup of a known
finite product for each tuple, not a simultaneous image or a compositum. -/
noncomputable section
namespace TorsionFields.Ground
open Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [Algebra K ℂ] (L : IntermediateField K ℂ)
  [FiniteDimensional K L] [IsAbelianGalois K L] {k n M : ℕ}

/-- The subgroups are supplied by the ground-prime calculation. -/
abbrev Tables (G : Type) [Group G] (n : ℕ) :=
  ∀ (k : ℕ) (_ : k ≤ n) (a : Fin k → Block k), Subgroup (Entry G (modulus n a) a)

def table (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (L : IntermediateField K ℂ)
    [Normal K L] (n : ℕ) [NeZero n] : Tables Gal(L/K) n :=
  fun _ _ a => (tuple x hx L (modulus n a) a).range

variable {L} [NeZero M] [NeZero n] {G : Type} [Group G] [Finite G]

def lookup {a : Fin k → Block k} (H : Subgroup (Entry G M a)) (g : G)
    (f : Entry G M a → ℂ) : ℂ :=
  letI : Fintype H := Fintype.ofFinite _
  fibre (fun r : H => r.val.1) g (fun r => f r.val)

def compute (T : Tables G n) (X q : ℂ) (g : G) :=
  lookup (T 0 (Nat.zero_le _) empty) g (baseAt q) +
    ∑ k : Levels n, ∑ a : Fin k.val → Block k.val,
      lookup (T k.val (mem_Icc.mp k.property).2 a) g (termAt X q)

def computeMean (T : Tables G n) (X : ℂ) (g : G) :=
  (∑ u : (ZMod n)ˣ, compute T X (principal n ^ u.val.val) g) / (Fintype.card (ZMod n)ˣ : ℂ)

/-- A fixed label contributes exactly the reciprocal of the degree. -/
private def AtLabel (g : Gal(L/K)) (f : Gal(ℂ/K) → ℂ) (z : ℂ) :=
  Mean (select (fun σ : Gal(ℂ/K) => σ.restrictNormal L) g f) (z / (Fintype.card Gal(L/K) : ℂ))

variable {g : Gal(L/K)} {f h : Gal(ℂ/K) → ℂ} {z y : ℂ}

private lemma AtLabel.add (hf : AtLabel g f z) (hh : AtLabel g h y) :
    AtLabel g (fun σ => f σ + h σ) (z+y) := by
  have he := Mean.add hf hh
  unfold AtLabel
  rw [add_div]
  convert he using 1
  ext σ
  simp [select,ite_add_ite]

private lemma AtLabel.sum {ι : Type} [Fintype ι] (f : ι → Gal(ℂ/K) → ℂ) (z : ι → ℂ)
    (hf : ∀ i, AtLabel g (f i) (z i)) : AtLabel g (fun σ => ∑ i, f i σ) (∑ i, z i) := by
  unfold AtLabel at *
  rw [sum_div]
  have he := Mean.sum univ _ _ (fun i _ => hf i)
  convert he using 1
  funext σ
  simp only [select]
  split <;> simp

private lemma AtLabel.div (hf : AtLabel g f z) (n : ℕ) :
    AtLabel g (fun σ => f σ / n) (z / n) := by
  have he := Mean.mul hf (n:ℂ)⁻¹
  unfold AtLabel
  rw [div_right_comm, div_eq_mul_inv (z / _)]
  convert he using 1
  funext σ
  simp only [select,div_eq_mul_inv]
  split <;> simp

private lemma AtLabel.project (hz : IsAlgebraic K z) (hf : AtLabel g (fun σ => σ z) y) :
    projected L z g = y :=
  (projected_of_mean hz g hf).trans (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

variable (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (g : Gal(L/K))

private theorem atLabel_lookup (a : Fin k → Block k) (v : Product L M a → ℂ) :
    AtLabel g (fun σ => v (tuple x hx L M a σ)) (lookup (tuple x hx L M a).range g v) := by
  let p := tuple x hx L M a
  let : Fintype p.range := Fintype.ofFinite _
  let π := (MonoidHom.fst _ _).comp p.range.subtype
  have hπ : Function.Surjective π := by
    intro d
    obtain ⟨σ,hσ⟩ := complex_restrict_surjective L d
    exact ⟨p.rangeRestrict σ,hσ⟩
  refine ⟨p.range,inferInstance,inferInstance,p.rangeRestrict,select π g (v ∘ Subtype.val),
    p.rangeRestrict_surjective,fun _ => rfl,?_⟩
  change fibre π g (v ∘ Subtype.val) / _ = _
  rw [fibre_weight _ hπ,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

private theorem atLabel_value {q : ℂ} (hq : q^n = 1) :
    AtLabel g (fun σ => σ (F (algebraMap K ℂ x) q))
      (compute (table x hx L n) (algebraMap K ℂ x) q g) := by
  simp_rw [image_sum x hx L hq]
  refine (atLabel_lookup x hx g empty (baseAt q (M := modulus n empty))).add ?_
  exact AtLabel.sum _ _ fun k => AtLabel.sum _ _ fun a =>
    atLabel_lookup x hx g a (termAt (algebraMap K ℂ x) q (M := modulus n a))

theorem compute_correct {q : ℂ} (hq : q^n = 1) :
    compute (table x hx L n) (algebraMap K ℂ x) q g = projected L (F (algebraMap K ℂ x) q) g :=
  ((atLabel_value x hx g hq).project (isAlgebraic_F x hx ⟨n,NeZero.pos n,hq⟩)).symm

theorem computeMean_correct (n : ℕ) [NeZero n] :
    computeMean (table x hx L n) (algebraMap K ℂ x) g =
      projected L (primitiveMean (algebraMap K ℂ x) n) g := by
  symm
  refine AtLabel.project (isAlgebraic_primitiveMean n x hx) ?_
  simp only [primitiveMean,map_div₀,map_sum,map_natCast]
  refine AtLabel.div (AtLabel.sum _ _ fun u => atLabel_value x hx g ?_) _
  rw [pow_right_comm,(principal_primitive n).pow_eq_one,one_pow]

end TorsionFields.Ground
