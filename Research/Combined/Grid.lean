import Research.Combined.Book
import Universal.Core

noncomputable section
namespace TorsionFields.Combined
open scoped Classical

/-- Integer coefficients, extended by zero off the defining rectangle. -/
def entry {k : ℕ} (b : Block k) (i j : ℕ) : ℂ :=
  if h : i < k+1 ∧ j < b.m then (b.num ⟨i,h.1⟩ ⟨j,h.2⟩ : ℂ) else 0

/-- Reading a family of grid blocks by one expression per array, uniformly in its size. -/
structure GridRow {k : ℕ → ℕ} (b : ∀ n, Block (k n)) : Prop where
  m : Idx (fun n => (b n).m)
  coeff : ∀ {i a c : ℕ → ℕ}, Idx i → Idx a → Idx c →
    Row (fun n => entry (b (i n)) (a n) (c n))

end TorsionFields.Combined
