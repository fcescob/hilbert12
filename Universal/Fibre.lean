import Universal.ActualTrace

/-! Averaging over different finite images, without any field composita in the
formula.  A joint image is only used to prove independence of the chosen image. -/
noncomputable section
namespace TorsionFields.Ground
open Finset IntermediateField
open scoped Classical BigOperators

section Abstract
variable {Γ : Type} [Group Γ] {f h : Γ → ℂ} {a b : ℂ}

/-- The arithmetic mean of a function factoring through a finite group. -/
def Mean (f : Γ → ℂ) (a : ℂ) : Prop :=
  ∃ (R : Type) (_ : Group R) (_ : Fintype R) (π : Γ →* R) (F : R → ℂ),
    Function.Surjective π ∧ (∀ σ, f σ = F (π σ)) ∧ a = 𝔼 r, F r

private theorem Mean.joint (hf : Mean f a) (hh : Mean h b) :
    ∃ (R : Type) (_ : Group R) (_ : Fintype R) (π : Γ →* R) (F H : R → ℂ),
      Function.Surjective π ∧ (∀ σ, f σ = F (π σ)) ∧ (∀ σ, h σ = H (π σ)) ∧
        a = (𝔼 r, F r) ∧ b = (𝔼 r, H r) := by
  obtain ⟨S,_,_,s,F,hs,hF,rfl⟩ := hf
  obtain ⟨T,_,_,t,H,ht,hH,rfl⟩ := hh
  let p := s.prod t
  let : Fintype p.range := Fintype.ofFinite _
  let u := (MonoidHom.fst S T).comp p.range.subtype
  let v := (MonoidHom.snd S T).comp p.range.subtype
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨σ,he⟩ := hs x
    exact ⟨p.rangeRestrict σ,he⟩
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨σ,he⟩ := ht x
    exact ⟨p.rangeRestrict σ,he⟩
  exact ⟨p.range, inferInstance, inferInstance, p.rangeRestrict, F ∘ u, H ∘ v,
    p.rangeRestrict_surjective,hF,hH,expect_quotient u hu F,expect_quotient v hv H⟩

theorem Mean.unique (hf : Mean f a) (hg : Mean f b) : a = b := by
  obtain ⟨_,_,_,_,_,_,hp,hF,hG,rfl,rfl⟩ := hf.joint hg
  apply expect_congr rfl
  intro r _
  obtain ⟨σ,rfl⟩ := hp r
  exact (hF σ).symm.trans (hG σ)

theorem Mean.add (hf : Mean f a) (hh : Mean h b) : Mean (fun σ => f σ + h σ) (a+b) := by
  obtain ⟨R,_,_,π,F,H,hp,hF,hH,rfl,rfl⟩ := hf.joint hh
  exact ⟨R,inferInstance,inferInstance,π,fun r => F r + H r,hp,
    fun σ => congrArg₂ (· + ·) (hF σ) (hH σ), (expect_add_distrib ..).symm⟩

theorem Mean.mul (hf : Mean f a) (c : ℂ) : Mean (fun σ => f σ * c) (a*c) := by
  obtain ⟨R,_,_,π,F,hp,hF,rfl⟩ := hf
  exact ⟨R,inferInstance,inferInstance,π,fun r => F r * c,hp,
    fun σ => congrArg (· * c) (hF σ),expect_mul ..⟩

theorem Mean.sum {ι : Type} (s : Finset ι) (f : ι → Γ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Mean (f i) (a i)) : Mean (fun σ => ∑ i ∈ s, f i σ) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨Unit,inferInstance,inferInstance,1,fun _ => 0,fun _ => ⟨1,rfl⟩,
      fun _ => rfl,(Fintype.expect_const _).symm⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end Abstract

section Label
variable {G R Γ : Type} [Group G] [Fintype G] [Group R] [Fintype R] [Group Γ]

/-- Actual uniform average over the fibre, with its own denominator. -/
def fibre (π : R → G) (g : G) (f : R → ℂ) : ℂ :=
  𝔼 r ∈ univ.filter (fun r => π r = g), f r

def select (π : Γ → G) (g : G) (f : Γ → ℂ) (σ : Γ) : ℂ :=
  if π σ = g then f σ else 0

lemma fibre_weight (π : R →* G) (hπ : Function.Surjective π) (g : G) (f : R → ℂ) :
    fibre π g f = (𝔼 r, select π g f r) * Fintype.card G := by
  have he := expect_quotient π hπ (fun d => if d = g then (1:ℂ) else 0)
  have hg : univ.filter (fun d => d = g) = {g} := by ext; simp
  simp only [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    hg, card_singleton, Nat.cast_one] at he
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hR : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := (div_eq_div_iff hG hR).mp he
  rw [one_mul] at h
  simp only [fibre,select,expect_eq_sum_div_card,card_univ,← sum_filter]
  rw [h, div_mul_eq_mul_div, mul_div_mul_right _ _ hG]

end Label

variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [FiniteDimensional K L] in
/-- Value of the translate on any common finite quotient of its orbit and the label. -/
theorem projected_fibre {R : Type} [Group R] [Fintype R] (read : Gal(ℂ/K) →* R)
    (ho : Function.Surjective read) (π : R →* Gal(L/K)) (hp : ∀ σ, π (read σ) = σ.restrictNormal L)
    {z : ℂ} (hz : IsAlgebraic K z) (f : R → ℂ) (hf : ∀ σ, σ z = f (read σ))
    (g : Gal(L/K)) : projected L z g = fibre π g f := by
  have hπ : Function.Surjective π := by
    intro a
    obtain ⟨σ,hσ⟩ := complex_restrict_surjective L a
    exact ⟨_,(hp σ).trans hσ⟩
  obtain ⟨ι,_,_,τ,hfix,htrace⟩ := tracePoint_average L hz
  have he (r : R) : projected L z (π r) = 𝔼 i, f (r * read (τ i)) := by
    obtain ⟨σ,rfl⟩ := ho r
    rw [hp,projected,AlgEquiv.restrictNormal_apply,htrace,Fintype.expect_eq_sum_div_card,
      map_div₀,map_sum,map_natCast,Fintype.expect_eq_sum_div_card]
    refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
    rw [← map_mul,← hf]; rfl
  let S := univ.filter (fun r => π r = g)
  have hs : S.Nonempty := (hπ g).imp fun r h => mem_filter.mpr ⟨mem_univ _,h⟩
  calc
    _ = 𝔼 r ∈ S, projected L z (π r) := by
      refine (expect_const hs _).symm.trans ?_
      exact expect_congr rfl fun r h => by rw [(mem_filter.mp h).2]
    _ = 𝔼 i, 𝔼 r ∈ S, f (r * read (τ i)) := by simp_rw [he]; rw [expect_comm]
    _ = _ := by
      refine Eq.trans ?_ (Fintype.expect_const (ι := ι) _)
      apply expect_congr rfl
      intro i _
      have hi := (hp (τ i)).trans ((AlgEquiv.restrictNormal_eq_one_iff L (τ i)).mpr (hfix i))
      exact expect_equiv (Equiv.mulRight (read (τ i))) (by simp [S, map_mul,hi]) (fun _ _ => rfl)

/-- The finite-mean rule for adding terms computed on independent joint images. -/
theorem projected_of_mean {z a : ℂ} (hz : IsAlgebraic K z) (g : Gal(L/K))
    (hm : Mean (select (fun σ : Gal(ℂ/K) => σ.restrictNormal L) g (fun σ => σ z)) a) :
    projected L z g = a * Fintype.card Gal(L/K) := by
  let E := normalClosure K K⟮z⟯ ℂ
  have : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hz.isIntegral
  have hn : IsNormalClosure K K⟮z⟯ E :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal K E := hn.normal
  have hE : z ∈ E := K⟮z⟯.le_normalClosure (mem_adjoin_simple_self _ _)
  let p := (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K)).prod
    (AlgEquiv.restrictNormalHom E : Gal(ℂ/K) →* Gal(E/K))
  let : Fintype p.range := Fintype.ofFinite _
  let π := (MonoidHom.fst _ _).comp p.range.subtype
  let f : p.range → ℂ := fun r => (r.1.2 ⟨z,hE⟩ : ℂ)
  have hπ : Function.Surjective π := by
    intro d
    obtain ⟨σ,hσ⟩ := complex_restrict_surjective L d
    exact ⟨p.rangeRestrict σ,hσ⟩
  have hf (σ : Gal(ℂ/K)) : σ z = f (p.rangeRestrict σ) :=
    (AlgEquiv.restrictNormal_commutes σ E ⟨z,hE⟩).symm
  rw [projected_fibre p.rangeRestrict p.rangeRestrict_surjective π (fun _ => rfl) hz f hf,
    fibre_weight π hπ]
  refine congrArg (· * _) (Mean.unique ?_ hm)
  exact ⟨p.range,inferInstance,inferInstance,p.rangeRestrict,select π g f,
    p.rangeRestrict_surjective,fun σ => by rw [select,select,hf]; rfl,rfl⟩

end TorsionFields.Ground
