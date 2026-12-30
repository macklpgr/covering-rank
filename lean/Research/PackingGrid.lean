import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi

/-! Count projected mesh positions and count lifts with the same packing estimate. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Real
open scoped Classical

variable {α : Type} {r : ℕ}

lemma packing (X : Finset α) (I : Finset (Fin r)) (v : α → Fin r → ℝ)
    (D : Fin r → ℝ) (hd : ∀ i ∈ I, 1 ≤ D i)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ I, v x i - v y i ≤ D i)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, (∀ i ∈ I, |v x i - v y i| < 1) → x = y) :
    (X.card : ℝ) ≤ ∏ i ∈ I, 2 * D i := by
  rcases X.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    exact prod_nonneg fun i hi => by linarith [hd i hi]
  choose a ha hmin using fun i => X.exists_min_image (fun x => v x i) h
  let f (x : α) (i : Fin r) := v x i - v (a i) i
  have hf (x) (hx : x ∈ X) (i) : 0 ≤ f x i := sub_nonneg.mpr (hmin i x hx)
  let K := I.pi (fun i => range (⌊D i⌋₊ + 1))
  have hb : X.card ≤ K.card := by
    refine card_le_card_of_injOn (fun x i _ => ⌊f x i⌋₊) ?_ ?_
    · intro x hx
      exact mem_pi.mpr fun i hi => mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (hdiam x hx _ (ha i) i hi)))
    intro x hx y hy he
    refine hsep x hx y hy fun i hi => ?_
    have heq : ⌊f x i⌋₊ = ⌊f y i⌋₊ := congrFun (congrFun he i) hi
    have hu := Nat.lt_floor_add_one (f x i)
    have hl := Nat.floor_le (hf x hx i)
    rw [heq] at hu hl
    have hv := Nat.lt_floor_add_one (f y i)
    have hw := Nat.floor_le (hf y hy i)
    unfold f at hu hl hv hw
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  unfold K at hb
  rw [card_pi] at hb
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_prod]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i hi
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ D i by linarith [hd i hi]),hd i hi]

/-- If two translates are in the same piece, their shift coordinates differ
by a whole number of periods. Distinct fundamental representatives therefore
produce integer-spaced unfolded coordinates. -/
lemma period_cancel {m : ℕ} {a b : ℤ} {x y : ℝ}
    (hx : 0 ≤ a ∧ a < (↑(2*m : ℕ):ℤ)) (hy : 0 ≤ b ∧ b < (↑(2*m : ℕ):ℤ))
    (hp : ∃ k : ℤ, x-y = 2*(m:ℝ)*k)
    (he : |((a:ℝ)-x) - (b-y)| < 1) : a = b ∧ x = y := by
  obtain ⟨k,hk⟩ := hp
  have h : a - b - 2*(m:ℤ)*k = 0 := by
    by_contra hn
    have h' : (1:ℝ) ≤ |(a:ℝ)-b-2*(m:ℝ)*k| := by exact_mod_cast Int.one_le_abs hn
    rw [← hk,show (a:ℝ)-b-(x-y) = (a-x)-(b-y) by ring] at h'
    exact he.not_ge h'
  have hab : a = b := by
    rcases lt_trichotomy k 0 with hlt|h0|hgt
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ 2*(m:ℤ) by omega)
      omega
    · subst k; simp at h; omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*(m:ℤ) by omega)
      omega
  have hz : 2*(m:ℤ)*k = 0 := by omega
  rw [show 2*(m:ℝ)*k = 0 by exact_mod_cast hz] at hk
  exact ⟨hab,sub_eq_zero.mp hk⟩

end Bukh.Rank.Moving
