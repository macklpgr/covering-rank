import Research.Starting
import Research.MovingWindows
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Recover the usual sumset and the generators of the progression
from the finite cover. This also checks the rank-zero convention. -/
noncomputable section
namespace Bukh.Rank
open Finset Real
open scoped Classical Pointwise

/-- The full rank and translate bound with an absolute constant, for
every finite nonempty set in an abelian group. -/
theorem sharp_rank : RankBound :=
  rank_of_moving_windows (C := 10^66) le_rfl moving_windows

variable {G : Type} [AddCommGroup G] {r : ℕ}

lemma grid_generators (φ : Grid r →+ G) (z : Grid r) :
    φ z = ∑ i, z i • φ (Pi.single i 1) := by
  simp_rw [← map_zsmul]
  rw [← map_sum]
  apply congrArg φ
  ext j
  rw [Finset.sum_apply, sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

/-- Theorem 1 with the sumset, subgroup, positive radii, generators,
and injectivity on the enlarged box written out. -/
theorem covering_rank : ∃ D : ℝ, 0 < D ∧
    ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
    ∀ K ε : ℝ, 2 ≤ K → ((A + A).card:ℝ) ≤ K * A.card → 0 < ε → ε ≤ 1 →
    ∀ h m : ℕ, (h:ℝ) ≤ log K / log 2 → 1 ≤ m →
    let κ := log K / log 2
    let j := ⌊κ + ε⌋₊
    ∃ (T P : Finset G) (r : ℕ) (H : AddSubgroup G) (l : Fin r → ℕ) (x : Fin r → G),
      A ⊆ T + P ∧ r ≤ j + h ∧ P.card ≤ A.card ∧
      (T.card:ℝ) ≤ (3*(m:ℝ))^(j+h) * exp (D * (κ * log ((2+κ)/ε)) *
        (1 + log ((2+κ)/(1+h)))^2) ∧
      H.carrier.Finite ∧ (∀ i, 0 < l i) ∧
      (∀ a, a ∈ P ↔ ∃ y ∈ H, ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ l i) ∧
        a = y + ∑ i, z i • x i) ∧
      ∀ y ∈ H, ∀ y' ∈ H, ∀ z z' : Fin r → ℤ, (∀ i, (z i).natAbs ≤ m * l i) →
        (∀ i, (z' i).natAbs ≤ m * l i) →
        y + ∑ i, z i • x i = y' + ∑ i, z' i • x i → y = y' ∧ z = z' := by
  obtain ⟨D,hD,h⟩ := sharp_rank
  refine ⟨D,hD,?_⟩
  intro G inst A ha K ε hk hK hε hε' h' m hh hm
  have hs : doubling A ≤ K := by
    rw [doubling_eq,div_le_iff₀ (by exact_mod_cast card_pos.mpr ha : (0:ℝ) < A.card)]
    exact hK
  obtain ⟨T,P,r,hc,⟨H,hf,l,φ,hl,hP,hi⟩,hr,hp,ht⟩ := h G A ha K ε hk hs hε hε' h' m hh hm
  refine ⟨T,P,r,H,l,fun i => φ (Pi.single i 1),?_,hr,hp,ht,hf,hl,?_,?_⟩
  · intro a ha'
    obtain ⟨t,h₁,b,h₂,he⟩ := hc a ha'
    exact mem_add.mpr ⟨t,h₁,b,h₂,he.symm⟩
  · simpa only [← grid_generators] using hP
  · simpa only [← grid_generators] using hi

end Bukh.Rank
