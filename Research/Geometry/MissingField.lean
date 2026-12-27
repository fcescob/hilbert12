import Research.Geometry.MissingQuotient

/-! From independent local directions to actual jointly disjoint abelian
extensions. The ambient abelian field `L` is allowed to be infinite. -/
noncomputable section
namespace TorsionFields.Geometry.Missing
open NumberField IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  {t : ℕ} [Fact t.Prime]

/-- The extension is cut out by a specific quotient of the Artin action,
and restriction of the subgroup fixing `L` still gives the whole quotient. -/
theorem exists_layer_quotient (n : ℕ) (hL : L ≤ KAb K) (h : FiniteOver L (rowFields (allRows K)))
    (hd : {v : Place ℚ | Direction K t v}.Infinite) :
    ∃ (E : IntermediateField K ℂ) (hE : E ≤ KAb K) (_ : FiniteDimensional K E)
      (e : Gal((restrict hE)/K) ≃* V t n), ∀ z, ∃ u : IdeleGroup K,
        Fixes (recK K u) L ∧ e (recKOn hE u) = z := by
  obtain ⟨χ,hp,ho,hi,hs⟩ := exists_quotient_fixing n hL h hd
  have surj : Function.Surjective χ := fun z => (hs z).imp fun _ h => h.2
  obtain ⟨E,hE,hf,e,he⟩ := exists_artin_quotient χ surj hp ho hi
  exact ⟨E,hE,hf,e,fun z => (hs z).imp fun u h => ⟨h.1,(he u).trans h.2⟩⟩

/-- The degree of the compositum is the product of the degrees of the
cyclic fields; linear disjointness holds for the entire compositum at once. -/
def IndependentLayers (L : IntermediateField K ℂ) (t n : ℕ) : Prop :=
  ∃ E : IntermediateField K ℂ, E ≤ KAb K ∧ FiniteDimensional K E ∧ IsGalois K E ∧
    Nonempty (Gal(E/K) ≃* V t n) ∧ E.LinearDisjoint L ∧
    ∃ F : Fin n → IntermediateField K ℂ,
      (∀ i, Module.finrank K (F i) = t ∧ IsGalois K (F i) ∧ IsCyclic Gal((F i)/K)) ∧
      (⨆ i, F i) = E ∧ Module.finrank K E = t ^ n

theorem independent_of_directions (n : ℕ) (hL : L ≤ KAb K) (h : FiniteOver L (rowFields (allRows K)))
    (hd : {v : Place ℚ | Direction K t v}.Infinite) : IndependentLayers L t n := by
  obtain ⟨E,hE,hf,e,he⟩ := exists_layer_quotient n hL h hd
  exact ⟨E,hE,hf,layers_of_recKOn hE hL e he⟩

/-- On every large prime quotient there is an actual arithmetic reciprocity
symbol fixing `L` whose order does not divide the proposed common exponent. -/
theorem not_killed_of_directions (hL : L ≤ KAb K) (h : FiniteOver L (rowFields (allRows K)))
    (hd : {v : Place ℚ | Direction K t v}.Infinite) {m : ℕ} (hm : ¬t ∣ m) :
    ∃ u : IdeleGroup K, Fixes (recK K u) L ∧ recK K u ^ m ≠ 1 := by
  obtain ⟨E,hE,_,e,he⟩ := exists_layer_quotient 1 hL h hd
  let z : V t 1 := fun _ => Multiplicative.ofAdd 1
  obtain ⟨u,hu,hz⟩ := he z
  refine ⟨u,hu,fun hpow => hm ?_⟩
  have hp : recKOn hE u ^ m = 1 := by
    change (AlgEquiv.restrictNormalHom (restrict hE) (recK K u)) ^ m = 1
    rw [← map_pow,hpow,map_one]
  have h1 : z ^ m = 1 := by rw [← hz,← map_pow,hp,map_one]
  have h2 := congrArg (fun x : V t 1 => (x 0).toAdd) h1
  change ((Multiplicative.ofAdd (1 : ZMod t)) ^ m).toAdd = 0 at h2
  rw [toAdd_pow] at h2
  change m • (1 : ZMod t) = 0 at h2
  rw [nsmul_eq_mul,mul_one] at h2
  exact (ZMod.natCast_eq_zero_iff m t).mp h2

#print axioms independent_of_directions
#print axioms not_killed_of_directions
end TorsionFields.Geometry.Missing
