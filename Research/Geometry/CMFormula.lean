import Research.Geometry.CMWordLevel
import Research.Geometry.CMResidueApprox
import Research.Geometry.CMCorrectedMap
import Research.Geometry.CMCorrects

/-! Simultaneous CM reciprocity with integral isogenies. All absolute
Galois elements are covered; neither a density assumption on an individual
conjugacy class nor a theorem about the field of moduli is used. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped Classical MonoidalCategory
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K}
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]

/-- The arithmetic condition includes all the local units, not only
representatives of principal reflex norm. -/
def UnitMap (B : Row K) [CMType (field B)] (G : GoodModel (field B) L L.val.toRingHom)
    (f : G.A.left ⟶ G.A.left) : Prop :=
  ∃ (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup (field B)) (h : x ∈ FiniteIdeleGroup.integralSubgroup),
    Corrects B γ x ∧ Acts G γ x (.of_mem_integralSubgroup h) f

structure HasFormula (B : Row K) [CMType (field B)] (G : GoodModel (field B) L L.val.toRingHom) : Prop where
  realize : ∀ (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup (field B)) (hx : Integral x),
    Corrects B γ x → ∃ f, Acts G γ x hx f
  finite : {f | UnitMap B G f}.Finite

/-- A compatible scalar can be chosen once and for all: divisibility of
levels makes each finite intersection nonempty, and the divisor and archimedean
bounds reduce the possible coefficients to a finite set. -/
theorem exists_certified_map (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ (G : GoodModel (field B) L L.val.toRingHom) (C : Comparisons K G), G.HasGenericLine →
      ∀ (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup (field B)) (hx : Integral x), Corrects B γ x →
        ∃ (f : G.A.left ⟶ G.A.left) (a : 𝓞 (field B)) (ha : a ≠ 0), Acts G γ x hx f ∧
          f ≫ C.back (γ.restrictNormal L) = G.mulMap a ∧
          Certificate (Fintype.card Gal(L/K)) (C.returnFactor (γ.restrictNormal L)) x (toUnit a ha) := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G C line γ x hx hc
  obtain ⟨S,hS,hw⟩ := word_list hB G C line
  have fin := finite_certificates (h := Fintype.card Gal(L/K)) Fintype.card_pos
    (C.returnFactor (γ.restrictNormal L)) x
  suffices H : ∃ a ∈ {z : 𝓞 (field B) | ∃ hz : z ≠ 0,
      Certificate (Fintype.card Gal(L/K)) (C.returnFactor (γ.restrictNormal L)) x (toUnit z hz)},
      ∀ n : ℕ, n ≠ 0 → C.AtLevel γ hx a n by
    obtain ⟨a,⟨ha,cert⟩,act⟩ := H
    obtain ⟨f,hf,he⟩ := C.exists_acts γ x hx a (fun n hn => act n hn hn)
    exact ⟨f,a,ha,hf,he,cert⟩
  apply finite_choice_levels fin (C.AtLevel γ hx) (fun _ _ _ hn dvd h => h.of_dvd hn dvd)
  intro n hn
  obtain ⟨D,_,_,test⟩ := Comparisons.exists_test_field G hn
  obtain ⟨l,hl,hd,cop,u,z,hy,hz,hu,he,hyn,hzn⟩ := exists_residueApprox hB hc hn D S hS
  obtain ⟨hb,hP⟩ := test _ _ hd
  obtain ⟨a,ha,cert,lev⟩ := (hw l hl).atLevel hx hn cop hb hP hu hz he hy hyn hzn
  exact ⟨a,⟨ha,cert⟩,lev⟩

/-- For unit inputs the certificate depends only on the finite comparison
index. Cancelling by the companion isogeny bounds the actual integral maps. -/
theorem hasFormula (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ (G : GoodModel (field B) L L.val.toRingHom),
      Comparisons K G → G.HasGenericLine → HasFormula B G := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G C line
  have H := exists_certified_map hB G C line
  refine ⟨fun γ x hx hc => ?_,?_⟩
  · obtain ⟨f,_,_,hf,_⟩ := H γ x hx hc
    exact ⟨f,hf⟩
  let S (σ : Gal(L/K)) := {a : 𝓞 (field B) | ∃ ha : a ≠ 0,
    Certificate (Fintype.card Gal(L/K)) (C.returnFactor σ) 1 (toUnit a ha)}
  have hs (σ : Gal(L/K)) : (S σ).Finite := finite_certificates Fintype.card_pos _ _
  let T (σ : Gal(L/K)) (a : 𝓞 (field B)) := {f | RelativeLinear (𝓞 (field B)) G.A G.A
    (baseAut σ) f ∧ f ≫ C.back σ = G.mulMap a}
  have ht (σ : Gal(L/K)) (a : 𝓞 (field B)) : (T σ a).Subsingleton := by
    rintro f ⟨hf,ef⟩ g ⟨hg,eg⟩
    exact C.factor_ext σ hf hg (ef.trans eg.symm)
  apply (Set.finite_iUnion fun σ => (hs σ).biUnion fun a _ => (ht σ a).finite).subset
  rintro f ⟨γ,x,hx,hc,hf⟩
  obtain ⟨u,a,ha,hu,he,d,r,s,t⟩ := H γ x (.of_mem_integralSubgroup hx) hc
  have eq := hf.unique hu
  subst f
  have hid : FiniteIdeleGroup.fractionalIdeal x = 1 := by
    change IdeleGroup.fractionalIdeal ((1,x) : IdeleGroup (field B)) = 1
    rw [← MonoidHom.mem_ker,IdeleGroup.fractionalIdeal_ker]
    exact hx
  rw [hid] at s
  exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion₂.mpr
    ⟨a,⟨ha,d,r,by rw [map_one]; exact s,t⟩,hu.1,he⟩⟩

/-- The input is just one half row. The field, the integral group, its
marking, and the finite set of unit corrections are all constructed. -/
theorem exists_formula (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∃ (T : IntermediateField K ℂ) (_ : NumberField T) (_ : IsGalois K T)
      (G : GoodModel (field B) T T.val.toRingHom), HasFormula B G := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  obtain ⟨T,_,_,G,line,⟨C⟩⟩ := exists_comparisons K (field B) (permutes_Φ_reflex hB)
  exact ⟨T,inferInstance,inferInstance,G,hasFormula hB G C line⟩

#print axioms exists_certified_map
#print axioms hasFormula
#print axioms exists_formula
end TorsionFields.Geometry.CMModel
