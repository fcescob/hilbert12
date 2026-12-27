import Research.Geometry.BranchDVR
import Research.Geometry.BranchCofinite
import Research.Geometry.BranchExpansion
import Research.Geometry.BranchSquare

/-! Simultaneous control of branch divisors by two auxiliary specializations. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory CoprimeLifting
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
  (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

section Composition
variable [IsLocallyNoetherian X] (f g : X ⟶ X)
  [IsFinite f] [IsFinite g] [IsDominant f] [IsDominant g]

include hn in
lemma clear_comp_of_value (x : X) (hx : HeightOne ((f ≫ g) x)) :
    Clear (f ≫ g) x ↔ Clear f x ∧ Clear g (f x) :=
  clear_comp_iff_of_heightOne f g hn hn ((heightOne_map_iff (f ≫ g) hn x).mp hx)

include hn in
lemma branch_comp : branch (f ≫ g) = branch g ∪ g '' branch f := by
  ext y
  constructor
  · rintro ⟨hy,x,rfl,h⟩
    rw [clear_comp_of_value hn f g x hy] at h
    rcases not_and_or.mp h with h | h
    · exact Or.inr ⟨f x,⟨(heightOne_map_iff g hn _).mp hy,x,rfl,h⟩,rfl⟩
    exact Or.inl ⟨hy,f x,rfl,h⟩
  · rintro (⟨hy,u,rfl,h⟩ | ⟨u,⟨hu,x,rfl,h⟩,rfl⟩)
    · obtain ⟨x,rfl⟩ := f.surjective u
      exact ⟨hy,x,rfl,fun hc => h ((clear_comp_of_value hn f g x hy).mp hc).2⟩
    · have hy := (heightOne_map_iff g hn _).mpr hu
      exact ⟨hy,x,rfl,fun hc => h ((clear_comp_of_value hn f g x hy).mp hc).1⟩

include π hn in
omit [LocallyOfFiniteType π] [QuasiCompact π] in
lemma coprime_branch (h : f ≫ g = g ≫ f) (hc : (degree f).Coprime (degree g)) :
    f ⁻¹' (branch g \ branch f) ⊆ branch g :=
  preimage_branch_sdiff π hn f g h hc (heightOne_map_iff f hn)
    (clear_comp_of_value hn f g) (clear_comp_of_value hn g f)
end Composition

/-- The pullback expands the total positive multiplicity on every unramified
height-one fibre. The finite set `T` simply enumerates its points. -/
def Expands (f : X ⟶ X) : Prop := ∃ w : X → ℕ, (∀ x, HeightOne x → 0 < w x) ∧
  ∀ y, HeightOne y → y ∉ branch f → ∀ T : Finset X, f ⁻¹' {y} ⊆ T →
    2 * w y ≤ ∑ x ∈ T with f x = y, w x

variable {I : Type*} (F : I → (X ⟶ X)) [∀ i, IsFinite (F i)] [∀ i, IsDominant (F i)]

include π hn in
theorem finite_of_coprime_maps (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (he : Expands f) (hc : ∀ i, (degree f).Coprime (degree (F i)))
    (hcomm : ∀ i, f ≫ F i = F i ≫ f) : (⋃ i, branch (F i)).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨w,hp,h⟩ := he
  exact finite_of_expansion f w (branch f) (finite_branch π f) _ (fun i => finite_branch π _)
    (fun _ x hx => hp x hx.1) (fun i => coprime_branch π hn _ _ (hcomm i) (hc i))
    (fun _ y hy => h y hy.1)

include π hn in
/-- The whole branch set is finite for a multiplicative family with
primary factorization and arbitrarily fresh expanding prime powers. -/
theorem finite_branch_family [CommMonoid I]
    (h1 : F 1 = 𝟙 X) (hmul : ∀ a b, F (a*b) = F b ≫ F a)
    (hpos : ∀ i, 0 < degree (F i))
    (hsplit : ∀ (i : I) (p : ℕ), p.Prime → ∃ a b : I,
      i = a*b ∧ (∃ n : ℕ, degree (F a) ∣ p^n) ∧ (degree (F b)).Coprime p)
    (hgood : ∀ N : ℕ, 0 < N → ∃ (p : ℕ) (i : I) (n : ℕ), p.Prime ∧ p.Coprime N ∧
      degree (F i) = p^n ∧ Expands (F i)) : (⋃ i, branch (F i)).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let δ : I →* ℕ := { toFun := fun i => degree (F i)
                      map_one' := by simp only [h1,degree_id]
                      map_mul' := fun a b => by simp only [hmul,degree_comp] }
  refine finite_of_coprime δ (fun i x => F i x) (fun i => branch (F i)) hpos
    (fun a b => by rw [hmul]; exact branch_comp hn _ _) hsplit ?_
  intro N hN
  obtain ⟨p,i,n,hp,hpn,hi,he⟩ := hgood N hN
  refine ⟨p,hp,hpn,finite_of_coprime_maps π hn
    (fun a : {a : I // (δ a).Coprime p} => F a.val) (F i) he (fun a => ?_) (fun a => ?_)⟩
  · rw [hi]; exact a.property.symm.pow_left n
  · rw [← hmul,← hmul,mul_comm]

#print axioms branch_comp
#print axioms coprime_branch
#print axioms finite_of_coprime_maps
#print axioms finite_branch_family
end TorsionFields.Geometry.VerticalBranch
