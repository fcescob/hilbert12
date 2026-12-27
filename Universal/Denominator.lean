import Universal.Grid

noncomputable section
open Module NumberField Finset Polynomial
open scoped Classical NumberField
namespace TorsionFields

private lemma clear_scalar (q : ℚ) (D : ℕ) (h : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * q.num, ?_⟩
  have he : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp q.num_div_den
  push_cast
  rw [he]
  ring

/-- The power basis need not be an integral basis: use the common denominator
of the integral basis in this particular power basis. -/
theorem exists_clears {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤) : ∃ D, Clears x D := by
  let b := integralBasis K
  let p := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) x) hx
  let ι := Free.ChooseBasisIndex ℤ (𝓞 K)
  let r (i : ι) (j : Fin p.dim) := p.basis.repr (b i) j
  let D := ∏ i : ι, ∏ j, (r i j).den
  have hD : 0 < D := prod_pos fun i _ => prod_pos fun j _ => (r i j).den_pos
  let M := Submodule.span ℤ (Set.range fun j : Fin p.dim => x^j.val)
  have hb (i : ι) : (D : K) * b i ∈ M := by
    have he := p.basis.sum_repr (b i)
    rw [← he, mul_sum]
    apply Submodule.sum_mem
    intro j _
    have hd : (r i j).den ∣ D :=
      (dvd_prod_of_mem (fun j => (r i j).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, (r i j).den) (mem_univ i))
    obtain ⟨z, hz⟩ := clear_scalar (r i j) D hd
    have hz' : (z : K) = (D : K) * algebraMap ℚ K (r i j) := by
      simpa using congrArg (algebraMap ℚ K) hz
    have hp : p.basis j = x^j.val := by rw [p.basis_eq_pow]; simp [p]
    have hmem : x^j.val ∈ M := Submodule.subset_span ⟨j,rfl⟩
    have hm := M.smul_mem z hmem
    rw [zsmul_eq_mul, hz', mul_assoc] at hm
    rw [hp, Algebra.smul_def]
    exact hm
  refine ⟨D,hD,fun z hz => ?_⟩
  have hspan : z ∈ Submodule.span ℤ (Set.range b) :=
    (mem_span_integralBasis K).mpr ⟨⟨z,hz⟩,rfl⟩
  clear hz
  have hm : (D : K) * z ∈ M := by
    induction hspan using Submodule.span_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hb i
    | zero => rw [mul_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
    | smul a b _ h => rw [mul_smul_comm]; exact M.smul_mem a h
  obtain ⟨Q,hdeg,he⟩ := (PowerBasis.mem_span_pow p.dim_ne_zero).mp hm
  refine ⟨Q,p.finrank.symm ▸ hdeg,?_⟩
  simpa [aeval_def] using he.symm

end TorsionFields
