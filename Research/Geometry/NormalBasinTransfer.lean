import Research.Geometry.NormalBasinFiber
import Research.Geometry.BlockTest

/-! Transfer from one normalized anchor. The two propagation rules are used
only on the open of the original model, not on tangent spaces of the
normalization. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.genericFiber} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  [IsProper Y.π] {b z q : Y.NormalPoint x} {g h : Id K} {U : Y.X.Opens}

/-- `P` is pointwise fixation and `D` is the stronger assertion about the
germ. After each inverse step the germ information comes from the same
moved base point, never from pulling back along the inverse step itself. -/
theorem normalBasin_transfer (hm : 0 < m) (hd : Y.DensePrimeTrees fix b)
    (hg : Y.normalAct fix g z = b) (hh : Y.normalAct fix h q = b)
    (hZ : Y.tangentPoint (Y.normalPush z) ∈ U) {S : Finset (Place K)}
    (hr : Y.NormalReturns fix S z) (P D : Y.Pt ℂ → Prop) (hz : D (Y.normalPush z))
    (start : ∀ t : Y.NormalPoint x, Y.NormalReturns fix S t → P (Y.normalPush t))
    (forward : ∀ a t, P t → P (Y.act a t))
    (transport : ∀ a t, Y.tangentPoint t ∈ U → Y.tangentPoint (Y.act a t) ∈ U → P t →
      (D t ↔ D (Y.act a t)))
    (undo : ∀ v ∈ S, ∀ r : ℕ, 0 < r → ∀ t s, Y.tangentPoint s ∈ U →
      Y.act (primeId v ^ r) t = s → Y.act (primeId v ^ r) s = s → P s → D s → P t) :
    P (Y.normalPush q) := by
  let V := (Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K)) ⁻¹ᵁ U
  have : Nonempty V := ⟨z.val (closedPoint ℂ), hZ⟩
  obtain ⟨k,b',z',q',hb',-,hkz,hkq,hg',hh',hzr,hbr,good⟩ :=
    Y.exists_normal_anchor_square_good fix hm hd hg hh hr V V ∅
  have arrow (a : Id K) {p t : Y.NormalPoint x} (e : Y.normalAct fix a p = t) :
      Y.act (a^m) (Y.normalPush p) = Y.normalPush t :=
    (Y.normalPush_normalAct fix a p).symm.trans (congrArg Y.normalPush e)
  have move (a : Id K) {p t : Y.NormalPoint x} (e : Y.normalAct fix a p = t)
      (hp : p.val (closedPoint ℂ) ∈ V) (ht : t.val (closedPoint ℂ) ∈ V)
      (hP : P (Y.normalPush p)) : D (Y.normalPush p) ↔ D (Y.normalPush t) := by
    rw [← arrow a e]
    exact transport _ _ hp (by rw [arrow a e]; exact ht) hP
  have hz' := (good z' (.inr (.inl hg'))).1
  have hPz' := start z' hzr
  have hDz' := (move k hkz hz' hZ hPz').mpr hz
  have hDb' := (move g hg' hz' hb' hPz').mp hDz'
  have all : ∀ t, Y.normalAct fix h t = b' → P (Y.normalPush t) := by
    refine Y.normalAct_fiber_induction fix h hbr (fun t => P (Y.normalPush t))
      (fun t _ => start t) ?_
    intro v hv n hn t s _ hs e ef hPs
    have hsU := (good s (.inr (.inr hs))).1
    have hDs := (move h hs hsU hb' hPs).mpr hDb'
    refine undo v hv (n*m) (Nat.mul_pos hn hm) (Y.normalPush t) (Y.normalPush s) hsU ?_ ?_ hPs hDs
    · rw [pow_mul]; exact arrow _ e
    · rw [pow_mul]; exact arrow _ ef
  rw [← arrow k hkq]
  exact forward _ _ (all q' hh')

#print axioms normalBasin_transfer
end TorsionFields.Geometry.Model
