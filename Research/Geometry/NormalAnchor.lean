import Research.Geometry.NormalAnchorTrees
import Research.Geometry.PoweredTerminal

/-! Anchors and common inverse images on the normalization. An auxiliary
prime can avoid both the residue characteristics and the degrees of any
finite list of operators. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting NumberField
open TorsionFields.Rigidity.TowerLifting
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  {b z q : Y.NormalPoint x}

/-- Each prime in the list has its own positive return time. -/
def NormalReturns (S : Finset (Place K)) (p : Y.NormalPoint x) : Prop :=
  ∀ r ∈ S, p ∈ Function.periodicPts (Y.normalAct fix (primeId r))

lemma normalReturns_iff (S : Finset (Place K)) (p : Y.NormalPoint x) :
    Y.NormalReturns fix S p ↔ ∀ r ∈ S, ∃ n : ℕ, 0 < n ∧ Y.normalAct fix (primeId r ^ n) p = p := by
  exact forall_congr' fun r => forall_congr' fun _ =>
    (PoweredTerminal.return_iff (Y.normalAction fix) (primeId r)).symm

lemma normalReturns_of_terminal (S : Finset (Place K))
    (hb : PoweredTerminal (Y.normalAction fix) b) : Y.NormalReturns fix S b :=
  fun r _ => (PoweredTerminal.iff_periodic (Y.normalAction fix)).mp hb (primeId r)

lemma normalReturns_act {S : Finset (Place K)} (hz : Y.NormalReturns fix S z) (a : Id K) :
    Y.NormalReturns fix S (Y.normalAct fix a z) :=
  fun r hr => (Y.normalAct_commute fix a (primeId r)).semiconj.mapsTo_periodicPts (hz r hr)

variable [IsProper Y.π]

lemma normalReturns_preimage {S : Finset (Place K)} {a : Id K}
    (hc : ∀ r ∈ S, (degree (Y.poweredMap fix a)).Coprime
      (degree (Y.poweredMap fix (primeId r))))
    (hz : Y.NormalReturns fix S z) (h : Y.normalAct fix a q = z) :
    Y.NormalReturns fix S q := fun r hr =>
  Y.normalAct_tree_subset_periodicPts fix a (primeId r) (hc r hr) (hz r hr) ⟨1, h⟩

omit [Algebra K ℂ] in
/-- A fresh prime works for the entire finite list and for every power of
the auxiliary operator. No lower bound on the degrees beyond positivity is used. -/
theorem exists_normal_auxiliary (hm : 0 < m) (S : Finset (Place K)) (A : Finset (Id K)) :
    ∃ v : Place K, v ∉ S ∧ (∀ r ∈ S, (norm v).Coprime (norm r)) ∧
      ∀ n : ℕ, (∀ a ∈ A, (degree (Y.poweredMap fix (primeId v ^ n))).Coprime
        (degree (Y.poweredMap fix a))) ∧
        ∀ r ∈ S, (degree (Y.poweredMap fix (primeId v ^ n))).Coprime
          (degree (Y.poweredMap fix (primeId r))) := by
  let D := fun a => degree (Y.poweredMap fix a)
  let M := ∏ r ∈ S, norm r * D (primeId r)
  let N := M * ∏ a ∈ A, D a
  have hn (r : Place K) : 1 < norm r := by
    let := Fintype.ofFinite (𝓞 K ⧸ r.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hN : 0 < N := Nat.mul_pos
    (Finset.prod_pos fun r _ => Nat.mul_pos (Nat.zero_lt_of_lt (hn r)) (Y.poweredMap_degree_pos fix _))
    (Finset.prod_pos fun _ _ => Y.poweredMap_degree_pos fix _)
  obtain ⟨v,p,e,_,hc,hv⟩ := exists_norm_power_avoiding K hN
  have hnorm : (norm v).Coprime N := by rw [hv]; exact hc.pow_left e
  have hS (r : Place K) (hr : r ∈ S) : norm r * D (primeId r) ∣ N :=
    (Finset.dvd_prod_of_mem (fun s => norm s * D (primeId s)) hr).trans (dvd_mul_right M _)
  have hnr (r : Place K) (hr : r ∈ S) : (norm v).Coprime (norm r) :=
    hnorm.of_dvd_right ((dvd_mul_right _ _).trans (hS r hr))
  have hvS : v ∉ S := fun h => (hn v).ne' (by simpa [Nat.Coprime] using hnr v h)
  refine ⟨v, hvS, hnr, fun n => ?_⟩
  obtain ⟨j,d,hj,hdeg,-⟩ := Y.poweredMap_prime fix hm v
  simp only [Y.poweredMap_pow, degree_pow] at hdeg
  have hdiv : D (primeId v) ∣ norm v ^ d := hdeg ▸ dvd_pow_self _ hj.ne'
  have hcop : (degree (Y.poweredMap fix (primeId v ^ n))).Coprime N := by
    simp only [Y.poweredMap_pow, degree_pow]
    exact ((hnorm.pow_left d).of_dvd_left hdiv).pow_left n
  exact ⟨fun a ha => hcop.of_dvd_right ((Finset.dvd_prod_of_mem D ha).trans (dvd_mul_left _ M)),
    fun r hr => hcop.of_dvd_right ((dvd_mul_left _ _).trans (hS r hr))⟩

/-- A prime-power inverse point in the prescribed open. The additional
operators in `A` can be chosen before the prime and the inverse level. -/
theorem exists_normal_inverse (hm : 0 < m) (hd : Y.DensePrimeTrees fix b)
    (S : Finset (Place K)) (A : Finset (Id K)) (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ k : Id K, (∃ (v : Place K) (n : ℕ), v ∉ S ∧ k = primeId v ^ n) ∧
      (∀ a ∈ A, (degree (Y.poweredMap fix k)).Coprime (degree (Y.poweredMap fix a))) ∧
      (∀ r ∈ S, (degree (Y.poweredMap fix k)).Coprime (degree (Y.poweredMap fix (primeId r)))) ∧
      ∃ b' : Y.NormalPoint x, Y.normalAct fix k b' = b ∧ b'.val (closedPoint ℂ) ∈ V := by
  obtain ⟨v, hv, -, hc⟩ := Y.exists_normal_auxiliary fix hm S A
  obtain ⟨n, b', he, hV⟩ := hd v V
  exact ⟨_, ⟨v,n,hv,rfl⟩, (hc n).1, (hc n).2, b', he, hV⟩

/-- Select an anchor inside an arbitrary nonempty open, with returns at
all the specified places. -/
theorem exists_normal_anchor (hm : 0 < m) (hd : Y.DensePrimeTrees fix b)
    (hb : PoweredTerminal (Y.normalAction fix) b) (S : Finset (Place K))
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ (z : Y.NormalPoint x) (g : Id K), z.val (closedPoint ℂ) ∈ V ∧
      Y.normalAct fix g z = b ∧ Y.NormalReturns fix S z := by
  obtain ⟨g,-,-,hc,z,hg,hV⟩ := Y.exists_normal_inverse fix hm hd S ∅ V
  exact ⟨z,g,hV,hg,Y.normalReturns_preimage fix hc (Y.normalReturns_of_terminal fix S hb) hg⟩

/-- Move a prescribed pair above `b` to a pair above a common point `b'`
in `V`. Only the anchor needs the prescribed returns, not `q`. -/
theorem exists_normal_anchor_square (hm : 0 < m) (hd : Y.DensePrimeTrees fix b)
    {g h : Id K} (hg : Y.normalAct fix g z = b) (hh : Y.normalAct fix h q = b)
    {S : Finset (Place K)} (hz : Y.NormalReturns fix S z)
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ (k : Id K) (b' z' q' : Y.NormalPoint x), b'.val (closedPoint ℂ) ∈ V ∧
      Y.normalAct fix k b' = b ∧ Y.normalAct fix k z' = z ∧ Y.normalAct fix k q' = q ∧
      Y.normalAct fix g z' = b' ∧ Y.normalAct fix h q' = b' ∧
      Y.NormalReturns fix S z' ∧ Y.NormalReturns fix S b' := by
  obtain ⟨k,-,hc,hS,b',hk,hV⟩ := Y.exists_normal_inverse fix hm hd S {g,h} V
  obtain ⟨z', hz'g, hz'⟩ := Y.normalAct_coprimeLift fix k g (hc g (by simp)) b' z (hk.trans hg.symm)
  obtain ⟨q', hq'h, hq'⟩ := Y.normalAct_coprimeLift fix k h (hc h (by simp)) b' q (hk.trans hh.symm)
  have hz'S := Y.normalReturns_preimage fix hS hz hz'
  exact ⟨k,b',z',q',hV,hk,hz',hq',hz'g,hq'h,hz'S,hz'g ▸ Y.normalReturns_act fix hz'S g⟩

#print axioms exists_normal_auxiliary
#print axioms exists_normal_anchor
#print axioms exists_normal_anchor_square
end TorsionFields.Geometry.Model
