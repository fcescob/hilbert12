import Research.Geometry.NormalAnchorReturns

/-! Induction from the part of a finite fiber periodic at every place in a
block. At each step the image under a single prime power is itself fixed by
that power. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  [IsProper Y.π]

/-- To propagate a property from simultaneous returns to the entire fiber,
it suffices to undo one prime power at a time, staying in the same fiber. -/
theorem normalAct_fiber_induction {b : Y.NormalPoint x} {S : Finset (Place K)}
    (h : Id K) (hb : Y.NormalReturns fix S b) (P : Y.NormalPoint x → Prop)
    (start : ∀ q, Y.normalAct fix h q = b → Y.NormalReturns fix S q → P q)
    (step : ∀ r ∈ S, ∀ n : ℕ, 0 < n → ∀ p q, Y.normalAct fix h p = b →
      Y.normalAct fix h q = b → Y.normalAct fix (primeId r ^ n) p = q →
      Y.normalAct fix (primeId r ^ n) q = q → P q → P p) :
    ∀ q, Y.normalAct fix h q = b → P q := by
  obtain ⟨N,hN,hret⟩ := Y.normalAct_fiber_returns fix h hb
  have descend (T : Finset (Place K)) (hT : T ⊆ S) (p : Y.NormalPoint x)
      (hp : Y.normalAct fix h p = b)
      (hper : ∀ r ∈ S, r ∉ T → p ∈ Function.periodicPts (Y.normalAct fix (primeId r))) : P p := by
    induction T using Finset.induction_on generalizing p with
    | empty => exact start p hp (fun r hr => hper r hr (Finset.notMem_empty _))
    | @insert r T _ ih =>
      have hr := hT (Finset.mem_insert_self r T)
      obtain ⟨he,hid⟩ := hret r hr N hN (dvd_refl _)
      let q := Y.normalAct fix (primeId r ^ N) p
      have hq : Y.normalAct fix h q = b := Y.normalAct_preserves_fiber fix h _ he hp
      refine step r hr N hN p q hp hq rfl (hid p hp) (ih ((Finset.subset_insert r T).trans hT) q hq ?_)
      intro v hv hvt
      by_cases e : v = r
      · subst v
        exact (PoweredTerminal.return_iff (Y.normalAction fix) (primeId r)).mp ⟨N,hN,hid p hp⟩
      · exact (Y.normalAct_commute fix (primeId r ^ N) (primeId v)).semiconj.mapsTo_periodicPts
          (hper v hv (by simp [e,hvt]))
  exact fun q hq => descend S (Finset.Subset.refl _) q hq fun _ hr hn => (hn hr).elim

#print axioms normalAct_fiber_induction
end TorsionFields.Geometry.Model
