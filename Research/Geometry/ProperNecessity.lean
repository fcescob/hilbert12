import Research.Geometry.SliceReturn
import Research.Geometry.TransientBlock
import Research.Geometry.StableControlled

/-! Passing from the stable image to every finite orbit. A single returning
prime on each arithmetic slice suffices for the inverse comparison. Neither
surjectivity nor reducedness is imposed on the input. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter
open scoped Classical
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K) [IsProper Y.π]
  {x : Y.genericFiber} {v : Place K}

omit [Algebra K ℂ] [IsProper Y.π] in
private lemma simultaneous_power {F : Type} [Field F] [Algebra K F] {P Q : Y.Pt F} {a : Id K}
    (hP : Y.act a P = Q) (hQ : Y.act a Q = Q) {k : ℕ} (hk : 0 < k) :
    Y.act (a^k) P = Q ∧ Y.act (a^k) Q = Q := by
  have hall (m : ℕ) : Y.act (a^m) Q = Q :=
    (Y.returnSubmonoid Q).pow_mem (show a ∈ Y.returnSubmonoid Q from hQ) m
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨by rw [pow_succ',Y.act_mul,hP,hall],hall _⟩

/-- The arithmetic support of a returning point is fixed already by the
first iterate. On the chosen open only that iterate needs to be étale. -/
theorem exists_transient_local_test
    (hx : ∀ᶠ l : Place K in cofinite, Y.genericEnd (primeId l) x = x)
    (hv : Y.genericEnd (primeId v) x = x) :
    ∃ V : Y.genericFiber.Opens, x ∈ V ∧ Y.TransientLocalTest x v V := by
  let y := Y.genericEnd Y.stableIdeal x
  have hs : Y.genericEnd Y.stableIdeal x = y := rfl
  obtain ⟨V,hV,H⟩ := Y.exists_slice_regular hs (Y.genericEnd_fixed_image hv hs)
  refine ⟨V,hV,?_⟩
  intro u M hfix Q P hQV hQ hP N hN hQQ hPQ hm
  have ret : Y.Returns Q v := ⟨N,hN,hQQ⟩
  have he := Y.geometricEnd_supportPoint_of_returns ret
  have fin : Y.FiniteOrbit P := (Y.finiteOrbit_act_iff (primeId v ^ N) P).mp
    (hPQ.symm ▸ Y.finiteOrbit_of_returns ret)
  obtain ⟨D,_,p,rfl⟩ := Y.defined_of_finiteOrbit fin
  have : NumberField D := NumberField.of_module_finite K D
  let q := Y.act (primeId v ^ N) p
  have eq : Y.change D.val q = Q := (Y.change_act D.val _ p).trans hPQ
  have hq : Y.act (primeId v ^ N) q = q := Y.change_injective D.val
    (by rw [Y.change_act,eq,hQQ])
  have heq : Y.supportPoint q = Y.supportPoint Q := (Y.supportPoint_change q D.val).symm.trans
    (congrArg Y.supportPoint eq)
  have hmq : ∀ᶠ n in atTop, Y.act (M.a n) q = q :=
    hm.mono fun n hn => Y.change_injective D.val (by rw [Y.change_act,eq,hn])
  obtain ⟨w,hw⟩ := exists_place_above D v
  let k := w.asIdeal.inertiaDeg (𝓞 K)
  have hk : 0 < k := Ideal.inertiaDeg_pos _ _
  obtain ⟨hpk,hqk⟩ := Y.simultaneous_power (P := p) (Q := q) rfl hq hk
  rw [← pow_mul] at hpk hqk
  have h := Y.eventually_act_of_slice_return w hw hx hv hs (Nat.mul_pos hN hk)
    (dvd_mul_left _ _) M hfix p q (by rwa [Y.supportPoint_change] at hP) (heq.symm ▸ hQ)
    (by rw [heq]; exact H _ hQV) (by rw [heq]; exact he) hpk hqk hmq
  exact h.mono fun n hn => by rw [← Y.change_act,hn]

/-- A non-surjective ideal operator can introduce only a finite enlargement
of the field of the stable image, including on all transient components. -/
theorem finiteOver_stable {d : ℕ} (hpos : 0 < Y.dim) (hdim : Y.dim ≤ ↑d) :
    FiniteOver Y.finiteField Y.stableSubsystem.model.finiteField := by
  obtain ⟨S,_,ha,hl,h⟩ := Y.stable_bounds hpos hdim
  have hs : ∀ B ∈ S, B = Set.univ ∨ HalfRow B := fun B hb => (ha B hb).imp_right And.left
  have ho := Y.eventually_blockTest_of_transient_local
    (fun _ hx _ hv => Y.exists_transient_local_test hx hv) h.cofinite_fixing
  apply (Y.finite_over_stable_iff hs (h.finiteOver hs) hl).mpr
  filter_upwards [ho] with l he u hu M P hp
  simpa only [pow_one] using he P hp u hu M

/-- Necessity for the whole field of all periodic points. -/
theorem classified {d : ℕ} (hpos : 0 < Y.dim) (hdim : Y.dim ≤ ↑d) : Classified d Y.periodicField := by
  rw [Y.periodicField_eq_finiteField]
  obtain ⟨S,hs,ha,hl,h⟩ := Y.stable_bounds hpos hdim
  exact Y.classified_of_stable_control h hs ha hl (Y.eventually_blockTest_of_transient_local
    (fun _ hx _ hv => Y.exists_transient_local_test hx hv) h.cofinite_fixing)

#print axioms exists_transient_local_test
#print axioms finiteOver_stable
#print axioms classified
end TorsionFields.Geometry.Model
