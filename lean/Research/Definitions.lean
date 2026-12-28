import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Prod


noncomputable section
namespace Bukh
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]
abbrev Grid (d : ℕ) := Fin d → ℤ

def doubling (A : Finset G) : ℝ := ((A ×ˢ A).image fun x => x.1 + x.2).card / (A.card : ℝ)

def Covers (A X P : Finset G) : Prop :=
  ∀ a ∈ A, ∃ c ∈ X, ∃ x ∈ P, a = c + x

end Bukh
