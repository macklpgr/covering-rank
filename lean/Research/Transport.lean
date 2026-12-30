import Research.Rank

/-! One-dimensional weighted sumset inequality by monotone transport.
The two inputs have an interval of length one at zero and length two at
every positive index. Output intervals all have length two. We remove
mass from the right ends in a fixed ratio until one interval is spent.
All integrals below are finite sums of lengths times constant densities. -/

noncomputable section
namespace Bukh.Rank
open Finset Real

def sliceWidth (i : ℕ) : ℝ := if i = 0 then 1 else 2

namespace Transport

private def span (k : ℕ) (x : ℝ) :=
  min x (2 * ((k+1 : ℕ) : ℝ)) - min x (2 * (k : ℝ))

private lemma span_nonneg (k : ℕ) (x : ℝ) : 0 ≤ span k x := by
  unfold span
  exact sub_nonneg.mpr (min_le_min_left _ (by push_cast; linarith))

private lemma span_mono (k : ℕ) {x y : ℝ} (h : x ≤ y) : span k x ≤ span k y := by
  unfold span
  push_cast
  rcases le_total y (2 * (k:ℝ)) with hy|hy
  · rw [min_eq_left (by linarith : x ≤ 2*((k:ℝ)+1)), min_eq_left (h.trans hy),
      min_eq_left (by linarith : y ≤ 2*((k:ℝ)+1)), min_eq_left hy]
    simp
  rcases le_total x (2 * (k:ℝ)) with hx|hx
  · rw [min_eq_left (by linarith : x ≤ 2*((k:ℝ)+1)), min_eq_left hx, sub_self]
    exact sub_nonneg.mpr (min_le_min_left _ (by linarith))
  · rw [min_eq_right hx, min_eq_right hy]
    exact sub_le_sub (min_le_min_right _ h) le_rfl

private lemma span_sum {W : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2 * W) :
    ∑ k ∈ range W, span k x = x := by
  unfold span
  rw [sum_range_sub (fun k : ℕ => min x (2 * (k:ℝ)))]
  simp [min_eq_left hx', min_eq_right hx]

private def area (c : ℕ → ℝ) (W : ℕ) (x : ℝ) :=
  ∑ k ∈ range W, span k x * c k

private lemma area_nonneg {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (W : ℕ) (x : ℝ) :
    0 ≤ area c W x := sum_nonneg fun k _ => mul_nonneg (span_nonneg _ _) (hc k)

private lemma area_le {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (W : ℕ) (x : ℝ) :
    area c W x ≤ 2 * ∑ k ∈ range W, c k := by
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (hc k)
  unfold span
  push_cast
  rcases le_total x (2 * (k:ℝ)) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left x (2 * ((k:ℝ) + 1))]
  · rw [min_eq_right h]
    linarith [min_le_right x (2 * ((k:ℝ) + 1))]

private lemma area_gain {c : ℕ → ℝ} {W j : ℕ} {x y r : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * ((j+1 : ℕ) : ℝ))
    (hj : j < W) (hr : ∀ k ≤ j, r ≤ c k) :
    (y - x) * r ≤ area c W y - area c W x := by
  have hw : y ≤ 2 * W := hy.trans (by gcongr; omega)
  have hspan : y - x = ∑ k ∈ range W, (span k y - span k x) := by
    rw [sum_sub_distrib, span_sum (hx.trans hxy) hw, span_sum hx (hxy.trans hw)]
  unfold area
  rw [hspan, sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  rw [← sub_mul]
  rcases le_or_gt k j with hk|hk
  · exact mul_le_mul_of_nonneg_left (hr k hk) (sub_nonneg.mpr (span_mono k hxy))
  · have h : y ≤ 2 * k := hy.trans (by gcongr; omega)
    have h' : y ≤ 2 * ((k+1 : ℕ) : ℝ) := h.trans (by gcongr; omega)
    simp only [span, min_eq_left h, min_eq_left h', min_eq_left (hxy.trans h),
      min_eq_left (hxy.trans h'), sub_self, zero_mul, le_refl]

/-- Match two end pieces of lengths at most `x` and `y`, exhausting one. -/
private lemma match_ends {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ δ ε : ℝ, 0 ≤ δ ∧ δ ≤ x ∧ 0 ≤ ε ∧ ε ≤ y ∧ (δ = x ∨ ε = y) ∧ δ * p = ε * q := by
  rcases hp.eq_or_lt with hp|hp
  · exact ⟨x, 0, hx, le_rfl, le_rfl, hy, Or.inl rfl, by simp [← hp]⟩
  rcases hq.eq_or_lt with hq|hq
  · exact ⟨0, y, le_rfl, hx, hy, le_rfl, Or.inr rfl, by simp [← hq]⟩
  rcases le_total (x*p) (y*q) with h|h
  · exact ⟨x, x*p/q, hx, le_rfl, by positivity, (div_le_iff₀ hq).mpr h,
      Or.inl rfl, (div_mul_cancel₀ _ hq.ne').symm⟩
  · exact ⟨y*q/p, y, by positivity, (div_le_iff₀ hp).mpr h, hy, le_rfl,
      Or.inr rfl, div_mul_cancel₀ _ hp.ne'⟩

private lemma matched_amgm {t a b δ ε : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : δ * (t^2 * a) = ε * b) :
    2 * t * (δ * a) ≤ (δ + ε) * √(a*b) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (2 * t * (δ * a)) ^ 2 = 4 * δ * a * (δ * (t^2 * a)) := by ring
    _ = (4 * δ * ε) * (a * b) := by rw [he]; ring
    _ ≤ (δ + ε)^2 * (a*b) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (δ - ε)]
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]

private def bounded (u : ℕ → ℝ) := ∀ i, 0 ≤ u i ∧ u i ≤ sliceWidth i
private def len (u : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, u i
private def mass (a u : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, u i * a i

private lemma len_nonneg {u : ℕ → ℝ} (hu : bounded u) (m : ℕ) :
    0 ≤ len u m := sum_nonneg fun i _ => (hu i).1

private lemma len_le {u : ℕ → ℝ} (hu : bounded u) (m : ℕ) :
    len u (m+1) ≤ 2 * (m:ℝ) + 1 := by
  induction m with
  | zero =>
    simpa [len, sliceWidth] using (hu 0).2
  | succ m ih =>
    have h : u (m+1) ≤ 2 := by simpa [sliceWidth] using (hu (m+1)).2
    unfold len at *
    rw [sum_range_succ _ (m+1)]
    push_cast
    linarith

private lemma shorten (a : ℕ → ℝ) {u : ℕ → ℝ} {m : ℕ}
    (hu : bounded u) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ u m) :
    ∃ u' : ℕ → ℝ, ∃ m' : ℕ, bounded u' ∧ m' ≤ m+1 ∧ (δ = u m → m' ≤ m) ∧
      len u' m' = len u (m+1) - δ ∧ mass a u' m' = mass a u (m+1) - δ * a m := by
  by_cases he : δ = u m
  · exact ⟨u, m, hu, by omega, fun _ => le_rfl, by simp [len, sum_range_succ, he],
      by simp [mass, sum_range_succ, he]⟩
  let v := fun i => if i = m then u m - δ else u i
  have hv : bounded v := by
    intro i
    by_cases hi : i = m
    · subst i
      simp only [v, if_pos rfl]
      exact ⟨sub_nonneg.mpr hd, (sub_le_self _ hδ).trans (hu m).2⟩
    · simpa only [v, if_neg hi] using hu i
  have hvu : ∀ i ∈ range m, v i = u i := fun i hi => if_neg (mem_range.mp hi).ne
  refine ⟨v, m+1, hv, le_rfl, fun h => (he h).elim, ?_, ?_⟩
  · unfold len
    rw [sum_range_succ, sum_range_succ u, sum_congr rfl hvu, show v m = u m - δ by simp [v]]
    ring
  · unfold mass
    rw [sum_range_succ, sum_range_succ (fun i => u i * a i),
      sum_congr rfl (fun i hi => congrArg (· * a i) (hvu i hi)),
      show v m = u m - δ by simp [v]]
    ring

private lemma transport_aux {a b c : ℕ → ℝ} {t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ k, 0 ≤ c k)
    (h : ∀ i j k : ℕ, k ≤ i+j → a i * b j ≤ c k ^ 2)
    (ht : 0 < t) {u v : ℕ → ℝ} (hu : bounded u) (hv : bounded v)
    {m n W : ℕ} (hw : m + n ≤ W + 1) (he : t^2 * mass a u m = mass b v n) :
    2 * t * mass a u m ≤ area c W (len u m + len v n) := by
  induction hs : m + n using Nat.strong_induction_on generalizing m n u v with
  | h s ih =>
    cases m with
    | zero =>
      rw [show mass a u 0 = 0 by simp [mass], mul_zero]
      exact area_nonneg hc _ _
    | succ m =>
    cases n with
    | zero =>
      rw [show mass b v 0 = 0 by simp [mass]] at he
      rw [(mul_eq_zero.mp he).resolve_left (by positivity), mul_zero]
      exact area_nonneg hc _ _
    | succ n =>
    obtain ⟨δ, ε, hδ, hd, hε, hf, hex, hmatch⟩ :=
      match_ends (mul_nonneg (sq_nonneg t) (ha m)) (hb n) (hu m).1 (hv n).1
    obtain ⟨u', m', hu', hm, hmd, hlu, hma⟩ := shorten a hu hδ hd
    obtain ⟨v', n', hv', hn, hnf, hlv, hmb⟩ := shorten b hv hε hf
    have hlt : m' + n' < s := by
      rcases hex with h'|h'
      · specialize hmd h'; omega
      · specialize hnf h'; omega
    have he' : t^2 * mass a u' m' = mass b v' n' := by
      rw [hma, hmb, mul_sub, he, ← hmatch]
      ring
    have hprev := ih (m'+n') hlt hu' hv' (by omega) he' rfl
    have hxy : len u' m' + len v' n' ≤ len u (m+1) + len v (n+1) := by
      rw [hlu, hlv]
      linarith
    have hy : len u (m+1) + len v (n+1) ≤ 2 * ((m+n+1 : ℕ) : ℝ) := by
      push_cast
      linarith [len_le hu m, len_le hv n]
    have hg := area_gain (c := c) (W := W)
      (add_nonneg (len_nonneg hu' m') (len_nonneg hv' n')) hxy hy (by omega)
      (fun k hk => Real.sqrt_le_iff.mpr ⟨hc k, h m n k hk⟩)
    have hchange : len u (m+1) + len v (n+1) - (len u' m' + len v' n') = δ + ε := by
      rw [hlu, hlv]; ring
    rw [hchange] at hg
    have hpay := (matched_amgm ht.le (ha m) (hb n) hδ hε hmatch).trans hg
    rw [hma, mul_sub] at hprev
    linarith only [hprev, hpay]

end Transport

open Transport in
/-- If every output density at `k ≤ i+j` dominates the geometric mean
of the two input densities, the square of the total output dominates the
product of input masses with widths `1, 2, 2, …`. -/
theorem weighted_transport {a b c : ℕ → ℝ} {m n W : ℕ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ k, 0 ≤ c k)
    (h : ∀ i j k : ℕ, k ≤ i+j → a i * b j ≤ c k ^ 2) (hw : m + n ≤ W + 1) :
    (∑ i ∈ range m, sliceWidth i * a i) * (∑ j ∈ range n, sliceWidth j * b j) ≤
      (∑ k ∈ range W, c k)^2 := by
  let A := mass a sliceWidth m
  let B := mass b sliceWidth n
  let C := ∑ k ∈ range W, c k
  change A * B ≤ C^2
  have hwid : bounded sliceWidth := fun i => ⟨by unfold sliceWidth; split <;> norm_num, le_rfl⟩
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (hwid i).1 (ha i)
  have hB : 0 ≤ B := sum_nonneg fun j _ => mul_nonneg (hwid j).1 (hb j)
  rcases hA.eq_or_lt with hA|hA
  · rw [← hA, zero_mul]; exact sq_nonneg _
  rcases hB.eq_or_lt with hB|hB
  · rw [← hB, mul_zero]; exact sq_nonneg _
  let t := √(B/A)
  have ht : 0 < t := by unfold t; positivity
  have he : t^2 * A = B := by
    rw [show t^2 = B/A from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hA.ne']
  have hg : 2*t*A ≤ 2*C :=
    (transport_aux ha hb hc h ht hwid hwid hw he).trans (area_le hc _ _)
  have hle : t*A ≤ C := by linarith
  calc
    A * B = (t*A)^2 := by rw [← he]; ring
    _ ≤ C^2 := by gcongr

end Bukh.Rank
