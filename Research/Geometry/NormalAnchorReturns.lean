import Research.Geometry.NormalAnchorOpen

/-! Return powers on the full fiber of the moved anchor. The exponents can
be enlarged independently after the point in the good open has been chosen. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IsLocalRing
open scoped Classical

/-- On a finite invariant set, all sufficiently divisible positive iterates
are idempotent. Injectivity on that set is not necessary. -/
private lemma finite_idempotent_iterate {X : Type*} {s : Set X} {f : X → X}
    (hs : s.Finite) (hm : Set.MapsTo f s s) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → n ∣ k → ∀ x ∈ s, f^[k] (f^[k] x) = f^[k] x := by
  have : Finite s := hs
  let F (i : ℕ) : s → s := (hm.iterate i).restrict _ _ _
  have he : ∃ i j : ℕ, i < j ∧ F i = F j := by
    obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite F
    rcases hij.lt_or_gt with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  obtain ⟨i,j,hij,e⟩ := he
  have hn := Nat.mul_pos (Nat.zero_lt_of_lt hij) (Nat.sub_pos_of_lt hij)
  refine ⟨_, hn, fun k hk hd x hx => ?_⟩
  have hik : i ≤ k := hij.le.trans (Nat.le_of_dvd hk ((dvd_mul_right j _).trans hd))
  have hper (y : X) (hy : y ∈ s) : Function.IsPeriodicPt f (j-i) (f^[i] y) := by
    change f^[j-i] (f^[i] y) = f^[i] y
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact congrArg Subtype.val (congrFun e.symm ⟨y,hy⟩)
  have hp := hper _ (hm.iterate (k-i) hx)
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hik] at hp
  obtain ⟨r, hr⟩ := (dvd_mul_left (j-i) j).trans hd
  have h := hp.mul_const r
  rw [← hr] at h
  exact h

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  {b : Y.NormalPoint x} {S : Finset (Place K)}

lemma normalAct_preserves_fiber (h a : Id K) (ha : Y.normalAct fix a b = b) :
    Set.MapsTo (Y.normalAct fix a) (Y.normalAct fix h ⁻¹' {b}) (Y.normalAct fix h ⁻¹' {b}) := by
  intro q hq
  exact (Y.normalAct_commute fix h a q).trans
    ((congrArg (Y.normalAct fix a) (show Y.normalAct fix h q = b from hq)).trans ha)

/-- Once an open contains the whole fiber, it contains all inverse-chain
vertices produced by arbitrary returns at the base, not only a fixed list. -/
lemma normalAct_mem_open_of_return (h a : Id K) (ha : Y.normalAct fix a b = b)
    {U : (Y.normalComponent x).Opens}
    (hU : ∀ q : Y.NormalPoint x, Y.normalAct fix h q = b → q.val (closedPoint ℂ) ∈ U)
    {q : Y.NormalPoint x} (hq : Y.normalAct fix h q = b) :
    (Y.normalAct fix a q).val (closedPoint ℂ) ∈ U :=
  hU _ (Y.normalAct_preserves_fiber fix h a ha hq)

variable [IsProper Y.π]

/-- Each return operator, raised to a common sufficiently divisible power,
fixes the base and projects the entire fiber to its own periodic part. -/
theorem normalAct_fiber_returns (h : Id K) (hb : Y.NormalReturns fix S b) :
    ∃ N : ℕ, 0 < N ∧ ∀ r ∈ S, ∀ n : ℕ, 0 < n → N ∣ n →
      Y.normalAct fix (primeId r ^ n) b = b ∧
      ∀ q : Y.NormalPoint x, Y.normalAct fix h q = b →
        Y.normalAct fix (primeId r ^ n) (Y.normalAct fix (primeId r ^ n) q) =
          Y.normalAct fix (primeId r ^ n) q := by
  have single (r : S) : ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      Y.normalAct fix (primeId r.val ^ n) b = b ∧
      ∀ q : Y.NormalPoint x, Y.normalAct fix h q = b →
        Y.normalAct fix (primeId r.val ^ n) (Y.normalAct fix (primeId r.val ^ n) q) =
          Y.normalAct fix (primeId r.val ^ n) q := by
    obtain ⟨d,hd,he⟩ := (Y.normalReturns_iff fix S b).mp hb r.val r.property
    obtain ⟨l,hl,hper⟩ := finite_idempotent_iterate (Y.finite_normalAct_fiber fix h b)
      (Y.normalAct_preserves_fiber fix h _ he)
    refine ⟨d*l, Nat.mul_pos hd hl, ?_⟩
    rintro n hn ⟨u, rfl⟩
    rw [mul_assoc] at hn ⊢
    rw [pow_mul, Y.normalAct_pow]
    exact ⟨(show Function.IsFixedPt (Y.normalAct fix (primeId r.val ^ d)) b from he).iterate _,
      fun q hq => hper _ (Nat.pos_of_mul_pos_left hn) (dvd_mul_right _ _) q hq⟩
  choose N hN h using single
  refine ⟨∏ r : S, N r, Finset.prod_pos fun i _ => hN i, ?_⟩
  intro r hr n hn hd
  exact h ⟨r,hr⟩ n hn ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).trans hd)

/-- All partial products stay in the same fiber. The full product makes every
point in that fiber periodic for all the selected primes simultaneously. -/
theorem normalAct_fiber_product (h : Id K) (hb : Y.NormalReturns fix S b) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : Place K → ℕ, (∀ r ∈ S, 0 < n r ∧ N ∣ n r) →
      ∀ T : Finset (Place K), T ⊆ S →
      let a := ∏ r ∈ T, primeId r ^ n r
      Y.normalAct fix a b = b ∧ ∀ q : Y.NormalPoint x, Y.normalAct fix h q = b →
        Y.normalAct fix h (Y.normalAct fix a q) = b ∧
        Y.NormalReturns fix T (Y.normalAct fix a q) := by
  obtain ⟨N,hN,hret⟩ := Y.normalAct_fiber_returns fix h hb
  refine ⟨N,hN,fun n hn T hT => ?_⟩
  let f := fun r => primeId r ^ n r
  have hr (r : Place K) (hr : r ∈ T) := hret r (hT hr) (n r)
    (hn r (hT hr)).1 (hn r (hT hr)).2
  have he : Y.normalAct fix (∏ r ∈ T, f r) b = b := by
    refine Finset.prod_induction f (fun a => Y.normalAct fix a b = b) ?_
      (Y.normalAct_one fix b) (fun r h => (hr r h).1)
    intro a c ha hc
    rw [Y.normalAct_mul, ha, hc]
  refine ⟨he, fun q hq => ⟨Y.normalAct_preserves_fiber fix h _ he hq, ?_⟩⟩
  intro r hrt
  have hp : Y.normalAct fix (f r) q ∈ Function.periodicPts (Y.normalAct fix (primeId r)) :=
    (PoweredTerminal.return_iff (Y.normalAction fix) (primeId r)).mp
      ⟨n r, (hn r (hT hrt)).1, (hr r hrt).2 q hq⟩
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem f hrt
  change Y.normalAct fix (∏ t ∈ T, f t) q ∈ _
  rw [hc, Y.normalAct_mul]
  exact (Y.normalAct_commute fix c (primeId r)).semiconj.mapsTo_periodicPts hp

#print axioms normalAct_mem_open_of_return
#print axioms normalAct_fiber_returns
#print axioms normalAct_fiber_product
end TorsionFields.Geometry.Model
