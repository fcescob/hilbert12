import Research.Geometry.MissingArtin
import Research.Geometry.MissingProjectionRank
import Research.Geometry.MissingExtension
import Research.Geometry.MissingLoss
import Research.Geometry.MissingLayers

/-! Project away the uniformly bounded obstruction to extending the local
characters. Surjectivity holds already on idèles fixing the entire input field. -/
noncomputable section
namespace TorsionFields.Geometry.Missing
open Filter Topology NumberField IntermediateField RayClass
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {t : ℕ} [Fact t.Prime]

private lemma open_units (K : Type) [Field K] [NumberField K] :
    IsOpen (U K : Set (IdeleGroup K)) := by
  have h : IsOpen (FiniteIdeleGroup.integralSubgroup (K := K) : Set (FiniteIdeleGroup K)) :=
    RestrictedProduct.isOpen_forall_mem (isOpen_finiteLocalUnits K)
  exact h.preimage continuous_snd

/-- Use distinct rational blocks, so a change realizing one prescribed
coordinate is invisible to every other coordinate. -/
private theorem block_product (s : ℕ) (H : Subgroup (IdeleGroup K))
    (hv : {v : Place ℚ | Direction K t v ∧ blockKernel (allRows K) v ≤ H}.Infinite) :
    ∃ χ : IdeleGroup K →* V t s, IsOpen (χ.ker : Set (IdeleGroup K)) ∧
      (∀ u : IdeleGroup K, u.2 = 1 → χ u = 1) ∧
      ∀ z, ∃ u ∈ U K, u ∈ H ∧ χ u = z := by
  let p := Set.Infinite.natEmbedding _ hv
  let v (i : Fin s) := (p i.val).val
  have hi : Function.Injective v := fun i j h => Fin.ext (p.injective (Subtype.ext h))
  choose f ho hf hu using fun i : Fin s => (p i.val).property.1
  let χ : IdeleGroup K →* V t s := MonoidHom.pi f
  refine ⟨χ,?_,?_,?_⟩
  · apply χ.ker.isOpen_of_mem_nhds (g := 1)
    have he : ∀ᶠ u in 𝓝 (1 : IdeleGroup K), ∀ i ∈ Finset.univ, u ∈ (f i).ker :=
      (eventually_all_finset _).mpr fun i _ => (ho i).eventually_mem (Subgroup.one_mem _)
    exact he.mono fun u h => MonoidHom.mem_ker.mpr (funext fun i => h i (Finset.mem_univ _))
  · intro u h
    funext i
    apply hf i u
    exact (component_eq_of_finite_eq (u := u) (t := 1) (v i) h).trans (map_one _)
  · intro z
    choose u hU he using fun i : Fin s => hu i (z i)
    refine ⟨∏ i, u i, Subgroup.prod_mem _ (fun i _ => (hU i).1.1),
      Subgroup.prod_mem _ (fun i _ => (p i.val).property.2 (hU i)),?_⟩
    funext i
    change f i (∏ j, u j) = z i
    rw [map_prod,Fintype.prod_eq_single i (fun j hj => hf i _
      ((hU j).2.2 _ (fun h => hj (hi h.symm))))]
    exact he i

/-- The extension from integral idèles is open-kernel because the integral
subgroup itself is open. No continuity of a chosen vector-space complement is needed. -/
theorem quotient_of_directions (n : ℕ) (H : Subgroup (IdeleGroup K))
    (hv : {v : Place ℚ | Direction K t v ∧ blockKernel (allRows K) v ≤ H}.Infinite) :
    ∃ χ : IdeleGroup K →* V t n, IdeleGroup.principalSubgroup K ≤ χ.ker ∧
      IsOpen (χ.ker : Set (IdeleGroup K)) ∧ (∀ u : IdeleGroup K, u.2 = 1 → χ u = 1) ∧
      ∀ z, ∃ u ∈ H, χ u = z := by
  obtain ⟨M,hM⟩ := exists_loss_bound K t
  obtain ⟨f,ho,hInf,h⟩ := block_product (M+n) H hv
  let l := f.comp (U K).subtype
  obtain ⟨q,hq,hk⟩ := project_away ((losses K t).map l) (Nat.add_le_add_right (hM _ l) n)
  obtain ⟨χ,hP,hχ⟩ := extend_character (U K) (IdeleGroup.principalSubgroup K) (q.comp l)
    (fun u hu => hk (Subgroup.mem_map.mpr ⟨u,hu,rfl⟩))
  have he (u : IdeleGroup K) (hu : u ∈ U K) : χ u = q (f u) := hχ ⟨u,hu⟩
  refine ⟨χ,hP,?_,?_,?_⟩
  · apply χ.ker.isOpen_of_mem_nhds (g := 1)
    apply mem_of_superset (inter_mem ((open_units K).mem_nhds (Subgroup.one_mem _))
      (ho.mem_nhds (Subgroup.one_mem _)))
    rintro u ⟨hu,hf⟩
    exact (he u hu).trans ((congrArg q (show f u = 1 from hf)).trans (map_one _))
  · intro u hu
    have hi : u ∈ U K := by
      change u.2 ∈ FiniteIdeleGroup.integralSubgroup
      rw [hu]; exact Subgroup.one_mem _
    rw [he u hi,hInf u hu,map_one]
  · intro z
    obtain ⟨w,rfl⟩ := hq z
    obtain ⟨u,hu,hH,rfl⟩ := h w
    exact ⟨u,hH,he u hu⟩

variable [Algebra K ℂ] {L : IntermediateField K ℂ}

omit [Fact t.Prime] in
lemma directions_fixing (hL : L ≤ KAb K) (h : FiniteOver L (rowFields (allRows K)))
    (hd : {v : Place ℚ | Direction K t v}.Infinite) :
    {v : Place ℚ | Direction K t v ∧ blockKernel (allRows K) v ≤ (recKOn hL).ker}.Infinite := by
  have he := ((finiteOver_rowFields_iff_finite_blockKernel (S := allRows K) hL
    (fun _ h => h)).mp h).2
  simp_rw [Subgroup.map_eq_bot_iff] at he
  refine (hd.sdiff (eventually_cofinite.mp he)).mono fun v hv => ⟨hv.1,?_⟩
  exact by_contra hv.2

/-- All characters survive on the subgroup fixing `L`, not just individually. -/
theorem exists_quotient_fixing (n : ℕ) (hL : L ≤ KAb K) (h : FiniteOver L (rowFields (allRows K)))
    (hd : {v : Place ℚ | Direction K t v}.Infinite) :
    ∃ χ : IdeleGroup K →* V t n, IdeleGroup.principalSubgroup K ≤ χ.ker ∧
      IsOpen (χ.ker : Set (IdeleGroup K)) ∧ (∀ u : IdeleGroup K, u.2 = 1 → χ u = 1) ∧
      ∀ z, ∃ u : IdeleGroup K, Fixes (recK K u) L ∧ χ u = z := by
  obtain ⟨χ,hp,ho,hi,hs⟩ := quotient_of_directions n _ (directions_fixing hL h hd)
  refine ⟨χ,hp,ho,hi,fun z => ?_⟩
  obtain ⟨u,hu,hz⟩ := hs z
  exact ⟨u,(recKOn_eq_one_iff _ _).mp hu,hz⟩

#print axioms quotient_of_directions
#print axioms exists_quotient_fixing
end TorsionFields.Geometry.Missing
