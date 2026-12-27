import Research.Geometry.TransientBlockLocal
import Research.Geometry.TransientLocusSupport
import Research.Geometry.TransientTreeAct

/-! Lift once on one auxiliary tree, move every partial product into its
test open, then remove the prime factors in the original model. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry NumberField Filter IsLocalRing Rigidity.TowerLifting
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {Y : Model K} [IsProper Y.π]
  {x : Y.genericFiber} {r v : Place K} {ℓ : Place ℚ} {S : Set (Row K)}

/-- The iterate reaching the cycle need not be a period. Extend it to a
multiple of the period; the new target has the same arithmetic support. -/
theorem TransientLocalTest.blockTest_of_returns {V : Y.genericFiber.Opens}
    (hl : Y.TransientLocalTest x r V)
    (hs : ∀ u ∈ blockKernel S ℓ, Fixes (recK K u) Y.stableSubsystem.model.finiteField)
    {c a : Y.Pt ℂ} (hV : Y.supportPoint c ∈ V) (hc : Y.supportPoint c ∈ closure {x})
    (ha : Y.supportPoint a ∈ closure {x}) {N : ℕ} (hN : 0 < N)
    (he : Y.act (primeId r ^ N) a = c) (hr : Y.Returns c r) (hb : Y.BlockTest S ℓ 1 c) :
    Y.BlockTest S ℓ 1 a := by
  have hsupport := Y.supportPoint_act_prime_pow_of_returns hr
  obtain ⟨b,hbpos,hfix⟩ := hr
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left N hbpos)
  let c' := Y.act (primeId r ^ d) c
  have hfix' : Y.act (primeId r ^ (b * N)) c' = c' := by
    have h : Y.act (primeId r ^ (b * N)) c = c := by
      rw [pow_mul]
      exact (Y.returnSubmonoid c).pow_mem hfix N
    rw [show c' = _ from rfl,Y.act_comm,h]
  have he' : Y.act (primeId r ^ (b * N)) a = c' := by rw [hd,pow_add,Y.act_mul,he]
  intro u hu M
  simp only [pow_one]
  refine hl u M (hs u hu) c' a ((hsupport d).symm ▸ hV) ((hsupport d).symm ▸ hc) ha
    (b * N) (Nat.mul_pos hbpos hN) hfix' he' ?_
  simpa only [pow_one] using hb.act (primeId r ^ d) u hu M

variable (Y)

/-- The full product is periodic at every place above `ℓ`. To go backwards
it suffices that each included prime has a test at that partial product. -/
theorem blockTest_of_transient_products (hs : ∀ u ∈ blockKernel S ℓ,
    Fixes (recK K u) Y.stableSubsystem.model.finiteField) (P : Y.Pt ℂ) (n : Place K → ℕ)
    (hn : ∀ r ∈ placesAbove K ℓ, 0 < n r)
    (hret : ∀ r ∈ placesAbove K ℓ, Y.Returns (Y.act (primeId r ^ n r) P) r)
    (ht : ∀ T : Finset (Place K), T ⊆ placesAbove K ℓ →
      let Q := Y.act (∏ r ∈ T, primeId r ^ n r) P
      Y.supportPoint Q ∈ closure {x} ∧ ∀ r ∈ T,
        ∃ V : Y.genericFiber.Opens, Y.supportPoint Q ∈ V ∧ Y.TransientLocalTest x r V) :
    Y.BlockTest S ℓ 1 P := by
  let Q (T : Finset (Place K)) := Y.act (∏ r ∈ T, primeId r ^ n r) P
  have hper (T : Finset (Place K)) (hT : T ⊆ placesAbove K ℓ) (r : Place K) (hr : r ∈ T) :
      Y.Returns (Q T) r := by
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem (fun t => primeId t ^ n t) hr
    dsimp only [Q]
    rw [hb,Y.act_mul]
    exact Y.returns_act (hret r (hT hr)) b
  have descend (T : Finset (Place K)) (hT : T ⊆ placesAbove K ℓ) :
      Y.BlockTest S ℓ 1 (Q T) → Y.BlockTest S ℓ 1 P := by
    induction T using Finset.induction_on with
    | empty => simp only [Q,Finset.prod_empty,Y.act_one,imp_self]
    | @insert r T hr ih =>
      intro h
      obtain ⟨hr',hT'⟩ := Finset.insert_subset_iff.mp hT
      obtain ⟨hc,hc'⟩ := ht _ hT
      obtain ⟨V,hV,hl⟩ := hc' r (Finset.mem_insert_self _ _)
      have he : Y.act (primeId r ^ n r) (Q T) = Q (insert r T) := by
        dsimp only [Q]
        rw [Finset.prod_insert hr,mul_comm,Y.act_mul]
      exact ih hT' (hl.blockTest_of_returns hs hV hc (ht T hT').1 (hn r hr') he
        (hper _ hT r (Finset.mem_insert_self _ _)) h)
  have ha : Y.ReturnsAbove (Q (placesAbove K ℓ)) ℓ :=
    fun r hr => hper _ (Finset.Subset.refl _) r (mem_placesAbove.mpr hr)
  refine descend _ (Finset.Subset.refl _) fun u hu M => ?_
  simpa only [pow_one] using ha.eventually_act_block hu M

/-- A tail chosen at the root works for the projection of every vertex of
the auxiliary tree. Periodicity is propagated on the normalization before
forgetting the branch. -/
theorem exists_transient_tree_tail (hv : Y.geometricEnd K (primeId v) x = x)
    (hr : Y.geometricEnd K (primeId r) x = x) (hc : (norm v).Coprime (norm r))
    {q : Y.NormalPoint x} (ho : Y.FiniteOrbit (Y.normalPush q)) :
    ∃ n : ℕ, 0 < n ∧ ∀ q' ∈ Tree (Y.normalActOf hv) q,
      Y.Returns (Y.act (primeId r ^ n) (Y.normalPush q')) r := by
  have hfin := Set.Finite.preimage' (f := Y.normalPush (x := x)) ho
    (fun P _ => Y.finite_normalPush_fiber x P)
  have hmem (i : ℕ) : (Y.normalActOf hr)^[i] q ∈
      Y.normalPush ⁻¹' Set.range (fun b => Y.act b (Y.normalPush q)) :=
    ⟨primeId r ^ i,(Y.normalPush_normalActOf_iterate hr i q).symm⟩
  obtain ⟨i,j,hij,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hfin
  have hper : (Y.normalActOf hr)^[j] q ∈ Function.periodicPts (Y.normalActOf hr) := by
    refine Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hij) ?_
    change (Y.normalActOf hr)^[j-i] ((Y.normalActOf hr)^[j] q) = (Y.normalActOf hr)^[j] q
    rw [← he,← Function.iterate_add_apply,Nat.sub_add_cancel hij.le,← he]
  refine ⟨j,Nat.zero_lt_of_lt hij,fun q' hq' => ?_⟩
  have htree := mapsTo_tree ((Y.normalActOf_commute hv hr).iterate_right j) q hq'
  obtain ⟨k,hk,hk'⟩ := Function.mem_periodicPts.mp
    (Y.normalActOf_prime_tree_subset_periodicPts hv hr hc hper htree)
  refine ⟨k,hk,?_⟩
  simpa only [Y.normalPush_normalActOf_iterate] using congrArg Y.normalPush hk'.isFixedPt.eq

/-- The lift depends on the rational block, but not on an idèle or a
moving approximation. All tail lengths are chosen before that lift. -/
theorem blockTest_of_transient_tree (hv : Y.geometricEnd K (primeId v) x = x)
    (hr : ∀ r ∈ placesAbove K ℓ, Y.genericEnd (primeId r) x = x ∧ (norm v).Coprime (norm r))
    (hl : ∀ r ∈ placesAbove K ℓ, ∃ V : Y.genericFiber.Opens, x ∈ V ∧ Y.TransientLocalTest x r V)
    (hs : ∀ u ∈ blockKernel S ℓ, Fixes (recK K u) Y.stableSubsystem.model.finiteField)
    {q : Y.NormalPoint x} (ho : Y.FiniteOrbit (Y.normalPush q))
    (hd : ∀ V : (Y.normalComponent x).Opens, Nonempty V →
      ∃ (k : ℕ) (q' : Y.NormalPoint x), (Y.normalActOf hv)^[k] q' = q ∧ q'.val (closedPoint ℂ) ∈ V) :
    Y.BlockTest S ℓ 1 (Y.normalPush q) := by
  choose! n hn hret using fun r (h : r ∈ placesAbove K ℓ) =>
    Y.exists_transient_tree_tail hv (hr r h).1 (hr r h).2 ho
  obtain ⟨W,hxW,hW⟩ := Y.exists_transient_product_open (fun r h => (hr r h).1) hl n
  have hx : x ∈ Set.range (Y.normalProjection x) := by
    rw [Y.range_normalProjection]
    exact subset_closure (Set.mem_singleton x)
  obtain ⟨z,hz⟩ := hx
  obtain ⟨k,q',hk,hq'⟩ := hd (Y.normalProjection x ⁻¹ᵁ W)
    ⟨⟨z,show Y.normalProjection x z ∈ W by rwa [hz]⟩⟩
  have hp : Y.supportPoint (Y.normalPush q') ∈ W := by
    rw [supportPoint,Y.genericPoint_normalPush]
    exact hq'
  have hc : Y.supportPoint (Y.normalPush q') ∈ closure {x} := by
    rw [supportPoint,Y.genericPoint_normalPush,← Y.range_normalProjection]
    exact Set.mem_range_self _
  have h := Y.blockTest_of_transient_products hs (Y.normalPush q') n hn
    (fun r h => hret r h q' ⟨k,hk⟩) (hW _ hp hc)
  rw [← hk,Y.normalPush_normalActOf_iterate]
  exact h.act _

#print axioms TransientLocalTest.blockTest_of_returns
#print axioms blockTest_of_transient_products
#print axioms exists_transient_tree_tail
#print axioms blockTest_of_transient_tree
end TorsionFields.Geometry.Model
