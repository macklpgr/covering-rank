import Research.Rank
import Mathlib.Data.Nat.Log

/-! A discrete bound for the union of the downsets that occur in a projected
fibre. We group all but one of the coordinates by their dyadic scales relative
to the side lengths of the containing box. The number of scales needed depends
only on the ratio of the box size to the bound on each downset. -/

namespace Bukh.Rank
open Finset

variable {d : ℕ}

/-- Count tuples by the lengths of a containing rectangle. -/
private lemma rectangle_bound {U : Finset (Fin d → ℕ)} (B : Fin d → ℕ)
    (h : ∀ z ∈ U, ∀ i, z i < B i) : U.card ≤ ∏ i, B i := by
  let V := Fintype.piFinset (fun i => range (B i))
  have hsub : U ⊆ V := fun z hz => Fintype.mem_piFinset.mpr fun i => mem_range.mpr (h z hz i)
  exact (card_le_card hsub).trans_eq (by simp [V, Fintype.card_piFinset])

/-- The full rectangle below a point in a downset is present. -/
lemma downset_point_bound {D : Finset (Fin d → ℕ)}
    (hD : ∀ y ∈ D, ∀ w, w ≤ y → w ∈ D) {z : Fin d → ℕ} (hz : z ∈ D) :
    ∏ i, (z i + 1) ≤ D.card := by
  let V := Fintype.piFinset (fun i => range (z i + 1))
  have hsub : V ⊆ D := fun w hw =>
    hD z hz w fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hw i))
  exact le_trans (by simp [V, Fintype.card_piFinset]) (card_le_card hsub)

private def scale (t L z : ℕ) := min t (Nat.log 2 (L / (z + 1)))

private lemma scale_upper {L z k t : ℕ} (hz : z < L) (hk : scale t L z = k) :
    2^k * (z + 1) ≤ L := by
  rw [← Nat.le_div_iff_mul_le (Nat.succ_pos z)]
  apply Nat.pow_le_of_le_log (Nat.div_pos hz (Nat.succ_pos z)).ne'
  exact hk.symm.le.trans (min_le_right _ _)

private lemma same_scale {L z w k t : ℕ} (hz : z < L)
    (hz' : scale t L z = k) (hw' : scale t L w = k) (hk : k < t) :
    z < 2 * (w + 1) := by
  have hlog : Nat.log 2 (L / (w + 1)) = k := by unfold scale at hw'; omega
  have hlt : L < 2^(k+1) * (w + 1) := by
    rw [← Nat.div_lt_iff_lt_mul (Nat.succ_pos w), ← hlog]
    exact Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ, mul_assoc] at hlt
  exact Nat.lt_of_succ_lt (Nat.lt_of_mul_lt_mul_left ((scale_upper hz hz').trans_lt hlt))

/-- If a coordinate reaches the final scale, this rectangle contains fewer
than twice the allowed number of points. -/
private lemma thin_rectangle {U : Finset (Fin d → ℕ)} {L : Fin d → ℕ} {t F : ℕ}
    (hL : ∀ z ∈ U, ∀ i, z i < L i)
    (hN : ∏ i, L i < 2^(t+1) * F) (j : Fin d) (hj : ∀ z ∈ U, scale t (L j) (z j) = t) :
    U.card ≤ 2 * F := by
  let B := fun i => if i = j then L i / 2^t else L i
  have hbox : U.card ≤ ∏ i, B i := by
    apply rectangle_bound
    intro z hz i
    by_cases hi : i = j
    · subst i
      simp only [B, if_pos rfl]
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr
        (by rw [mul_comm]; exact scale_upper (hL z hz j) (hj z hz))
    · simpa [B, hi] using hL z hz i
  have hc : 2^t * U.card ≤ ∏ i, L i := by
    apply (Nat.mul_le_mul_left _ hbox).trans
    rw [← univ.mul_prod_erase B (mem_univ j), ← univ.mul_prod_erase L (mem_univ j),
      ← mul_assoc]
    apply Nat.mul_le_mul
    · simp only [B, if_pos rfl]
      exact Nat.mul_div_le _ _
    · exact (prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1).le
  rw [pow_succ, mul_assoc] at hN
  exact (Nat.lt_of_mul_lt_mul_left (hc.trans_lt hN)).le

/-- Slice only the last `d` coordinates. Within a slice, take a point
maximizing the first coordinate. All the other coordinates are bounded by
twice their lengths at that point, unless a final scale occurs. -/
private lemma slice_bound {U : Finset (Fin (d+1) → ℕ)} {L : Fin (d+1) → ℕ}
    {t F : ℕ} (hL : ∀ z ∈ U, ∀ i, z i < L i)
    (hF : ∀ z ∈ U, ∏ i, (z i + 1) ≤ F) (hN : ∏ i, L i < 2^(t+1) * F)
    (k : Fin d → ℕ) (hk : ∀ i, k i ≤ t)
    (hs : ∀ z ∈ U, ∀ i : Fin d, scale t (L i.succ) (z i.succ) = k i) :
    U.card ≤ F * 2^d := by
  by_cases hc : ∃ i, k i = t
  · obtain ⟨i, hi⟩ := hc
    have hthin := thin_rectangle hL hN i.succ (fun z hz => (hs z hz i).trans hi)
    have hd : 2 ≤ 2^d := by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ d from i.pos)
    exact hthin.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hd)
  rcases U.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨w, hw, hwmax⟩ := U.exists_max_image (fun z => z 0) hne
  let B := Fin.cons (α := fun _ : Fin (d+1) => ℕ) (w 0 + 1) (fun i : Fin d => 2 * (w i.succ + 1))
  have hbox : U.card ≤ ∏ i, B i := by
    apply rectangle_bound
    intro z hz i
    cases i using Fin.cases with
    | zero => exact Nat.lt_succ_of_le (hwmax z hz)
    | succ i =>
      rw [show B i.succ = 2 * (w i.succ + 1) by simp [B]]
      exact same_scale (hL z hz _) (hs z hz i) (hs w hw i)
        ((hk i).lt_of_ne (fun h => hc ⟨i, h⟩))
  refine hbox.trans (le_trans ?_ (Nat.mul_le_mul_right _ (hF w hw)))
  simp only [B, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin]
  exact le_of_eq (by ac_rfl)

/-- The product bound for a finite set of tuples inside an initial box.
The logarithm and division are both rounded down. -/
theorem product_region_card {F : ℕ} {L : Fin d → ℕ} {U : Finset (Fin d → ℕ)}
    (hL : ∀ z ∈ U, ∀ i, z i < L i) (hF : ∀ z ∈ U, ∏ i, (z i + 1) ≤ F) :
    U.card ≤ F * (2 * (Nat.log 2 ((∏ i, L i) / F) + 1)) ^ (d - 1) := by
  rcases U.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  have hpos : 0 < F := lt_of_lt_of_le (prod_pos fun i _ => Nat.succ_pos _) (hF w hw)
  cases d with
  | zero =>
    have h1 : U.card ≤ 1 := by simpa using rectangle_bound L hL
    simpa using (h1.trans hpos)
  | succ d =>
    let t := Nat.log 2 ((∏ i, L i) / F)
    let f := fun (z : Fin (d+1) → ℕ) (i : Fin d) => scale t (L i.succ) (z i.succ)
    let K := Fintype.piFinset (fun _ : Fin d => range (t+1))
    have hN : ∏ i, L i < 2^(t+1) * F := by
      rw [← Nat.div_lt_iff_lt_mul hpos]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hK : Set.MapsTo f (↑U) (↑K) := fun z _ =>
      Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    rw [card_eq_sum_card_fiberwise hK]
    refine le_trans (b := ∑ _k ∈ K, F * 2^d) (sum_le_sum ?_) ?_
    · intro k hk
      refine slice_bound (fun z hz => hL z (mem_filter.mp hz).1)
        (fun z hz => hF z (mem_filter.mp hz).1) hN k (fun i => ?_) ?_
      · exact Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hk i))
      · exact fun z hz i => congrFun (mem_filter.mp hz).2 i
    · have hc : K.card = (t+1)^d := by simp [K, Fintype.card_piFinset]
      rw [sum_const, smul_eq_mul, hc, Nat.succ_sub_one, mul_pow]
      change (t+1)^d * (F * 2^d) ≤ F * (2^d * (t+1)^d)
      exact le_of_eq (by ac_rfl)

/-- Union estimate for the projected fibre. Every point is in some
downset of size at most `F`. There is no bound on the number of downsets. -/
theorem downset_union_card {F : ℕ} {L : Fin d → ℕ} {U : Finset (Fin d → ℕ)}
    (hL : ∀ z ∈ U, ∀ i, z i < L i)
    (hU : ∀ z ∈ U, ∃ D : Finset (Fin d → ℕ), z ∈ D ∧ D.card ≤ F ∧
      ∀ y ∈ D, ∀ w, w ≤ y → w ∈ D) :
    U.card ≤ F * (2 * (Nat.log 2 ((∏ i, L i) / F) + 1)) ^ (d - 1) := by
  apply product_region_card hL
  intro z hz
  obtain ⟨D, hzD, hF, hD⟩ := hU z hz
  exact (downset_point_bound hD hzD).trans hF

end Bukh.Rank
