import Research.WeightDefs
import Research.Transport
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Weighted expansion of downsets by induction on the number of coordinates.
Splitting at an integer height contributes weight one on the zero slice and
two on every positive slice. The induction hypothesis controls every output
slice below the sum of the two input heights, as required by transport. -/

namespace Bukh.Rank
open Finset
open scoped Pointwise

namespace Slices

variable {d : ℕ} {P Q : Finset (Grid (d+1))}

private def height (z : Grid (d+1)) := (z 0).toNat
private def rest (z : Grid (d+1)) : Grid d := fun i => z i.succ
private def join (i : ℕ) (w : Grid d) : Grid (d+1) :=
  Fin.cons (α := fun _ : Fin (d+1) => ℤ) i w
private def level (P : Finset (Grid (d+1))) (i : ℕ) :=
  (P.filter fun z => height z = i).image rest

private lemma join_mem {i : ℕ} {w : Grid d} (hw : join i w ∈ P) : w ∈ level P i := by
  refine mem_image.mpr ⟨join i w, mem_filter.mpr ⟨hw, ?_⟩, ?_⟩
  · simp [height, join]
  · ext j; simp [rest, join]

private lemma lower_mem (hp : IsDown P) {i : ℕ} {w : Grid d} (hw : w ∈ level P i)
    {j : ℕ} (hj : j ≤ i) {v : Grid d} (hv : ∀ a, 0 ≤ v a) (hvw : v ≤ w) :
    join j v ∈ P := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
  obtain ⟨hz, he⟩ := mem_filter.mp hz
  obtain ⟨hpos, hdown⟩ := hp z hz
  apply hdown
  · intro a
    cases a using Fin.cases with
    | zero => simp [join]
    | succ a => simpa [join] using hv a
  · intro a
    cases a using Fin.cases with
    | zero =>
      simp only [join, Fin.cons_zero]
      unfold height at he
      have := hpos 0
      omega
    | succ a => simpa [join, rest] using hvw a

private lemma level_down (hp : IsDown P) (i : ℕ) : IsDown (level P i) := by
  intro w hw
  refine ⟨?_, fun v hv hle => join_mem (lower_mem hp hw le_rfl hv hle)⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
  exact fun a => (hp z (mem_filter.mp hz).1).1 a.succ

private lemma add_levels (hp : IsDown P) (hq : IsDown Q) (i j k : ℕ) (hk : k ≤ i+j) :
    level P i + level Q j ⊆ level (P+Q) k := by
  intro z hz
  obtain ⟨w, hw, v, hv, rfl⟩ := mem_add.mp hz
  have hw' := lower_mem hp hw (min_le_right k i) (level_down hp i w hw).1 le_rfl
  have hv' := lower_mem hq hv (show k-i ≤ j by omega) (level_down hq j v hv).1 le_rfl
  apply join_mem
  rw [show join k (w+v) = join (min k i) w + join (k-i) v by
    ext a
    cases a using Fin.cases with
    | zero => simp only [join, Fin.cons_zero, Pi.add_apply]; omega
    | succ a => simp [join]]
  exact add_mem_add hw' hv'

private lemma sum_card_levels (P : Finset (Grid (d+1))) (W : ℕ) :
    ∑ k ∈ range W, (level P k).card ≤ P.card := by
  refine le_trans (b := ∑ k ∈ range W, (P.filter fun z => height z = k).card)
    (sum_le_sum fun _ _ => card_image_le) ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

private lemma rest_inj (hp : IsDown P) (i : ℕ) :
    Set.InjOn (rest (d := d)) (P.filter fun z => height z = i) := by
  intro z hz w hw e
  obtain ⟨hz, hz'⟩ := mem_filter.mp hz
  obtain ⟨hw, hw'⟩ := mem_filter.mp hw
  ext a
  cases a using Fin.cases with
  | zero =>
    have := (hp z hz).1 0
    have := (hp w hw).1 0
    unfold height at hz' hw'
    omega
  | succ a => exact congrFun e a

private def term {r : ℕ} (z : Grid r) : ℕ :=
  2 ^ (univ.filter fun i => 0 < z i).card

private lemma split_term (z : Grid (d+1)) :
    (term z : ℝ) = sliceWidth (height z) * term (rest z) := by
  unfold term
  rw [card_filter, Fin.sum_univ_succ, card_filter, pow_add]
  unfold height sliceWidth rest
  by_cases h : 0 < z 0
  · simp [h, show (z 0).toNat ≠ 0 by omega]
  · simp [h, show (z 0).toNat = 0 by omega]

private lemma split_weight (hp : IsDown P) :
    (weight P : ℝ) =
      ∑ i ∈ range (P.sup height + 1), sliceWidth i * (weight (level P i) : ℝ) := by
  have hmap : ∀ z ∈ P, height z ∈ range (P.sup height + 1) :=
    fun _ hz => mem_range.mpr (Nat.lt_succ_of_le (le_sup hz))
  change (↑(∑ z ∈ P, term z) : ℝ) = _
  rw [← sum_fiberwise_of_maps_to hmap term, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  change _ = sliceWidth i * (↑(∑ z ∈ level P i, term z) : ℝ)
  unfold level
  rw [sum_image (rest_inj hp i), Nat.cast_sum, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [split_term, (mem_filter.mp hz).2]

end Slices

open Slices in
/-- Weighted expansion for downsets in the nonnegative orthant. -/
theorem weight_sumset {d : ℕ} {P Q : Finset (Grid d)} (hp : IsDown P) (hq : IsDown Q) :
    weight P * weight Q ≤ (P + Q).card ^ 2 := by
  induction d with
  | zero =>
    have hw (U : Finset (Grid 0)) : weight U = U.card := by simp [weight]
    rw [hw, hw]
    rcases P.eq_empty_or_nonempty with hP|hP
    · simp [hP]
    rcases Q.eq_empty_or_nonempty with hQ|hQ
    · simp [hQ]
    have hl := Nat.mul_le_mul (card_le_one_of_subsingleton P) (card_le_one_of_subsingleton Q)
    have hr : 1 ≤ (P + Q).card := card_pos.mpr (hP.add hQ)
    exact hl.trans (by simpa using Nat.pow_le_pow_left hr 2)
  | succ d ih =>
    let a := fun i => (weight (level P i) : ℝ)
    let b := fun j => (weight (level Q j) : ℝ)
    let c := fun k => ((level (P+Q) k).card : ℝ)
    let W := P.sup height + Q.sup height + 1
    have h : ∀ i j k : ℕ, k ≤ i+j → a i * b j ≤ c k ^ 2 := by
      intro i j k hk
      have hsub := card_le_card (add_levels hp hq i j k hk)
      have h' := (ih (level_down hp i) (level_down hq j)).trans (Nat.pow_le_pow_left hsub 2)
      unfold a b c
      exact_mod_cast h'
    have hle : (weight P : ℝ) * weight Q ≤ (∑ k ∈ range W, c k)^2 := by
      rw [split_weight hp, split_weight hq]
      exact weighted_transport (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
        (fun _ => Nat.cast_nonneg _) h (by unfold W; omega)
    have hc : ∑ k ∈ range W, c k ≤ ((P+Q).card : ℝ) := by
      unfold c
      exact_mod_cast sum_card_levels (P+Q) W
    have hfinal := hle.trans (pow_le_pow_left₀
      (sum_nonneg fun k _ => Nat.cast_nonneg _) hc 2)
    exact_mod_cast hfinal

end Bukh.Rank
