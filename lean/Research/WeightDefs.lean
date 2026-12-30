import Research.Rank

/-! Downsets and the weighted count in the integer coordinates. -/

namespace Bukh.Rank

def IsDown {d : ℕ} (P : Finset (Grid d)) : Prop :=
  ∀ x ∈ P, (∀ i, 0 ≤ x i) ∧ ∀ y : Grid d, (∀ i, 0 ≤ y i) → y ≤ x → y ∈ P

def weight {d : ℕ} (P : Finset (Grid d)) : ℕ :=
  ∑ z ∈ P, 2 ^ (Finset.univ.filter (fun i => 0 < z i)).card

end Bukh.Rank
