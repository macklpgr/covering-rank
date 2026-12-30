import Research.Clusters
import Research.Flags

/-! Uniform costs for the two lists. They are measured at the original
doubling parameter, even when the current box has much smaller rank. -/

noncomputable section
namespace Bukh.Rank.Moving
open Finset Module Real

variable {K ε w v : ℝ} {r s d : ℕ}

/-- A common bound for the factors arising from counting, packing,
rounding, and the loss in retaining only the larger pieces. -/
private lemma log_factor (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : (r:ℝ) ≤ 10^33 * kappa K) {x : ℝ} {n : ℕ} (hn : n ≤ r)
    (hx : 0 < x) (hx' : x ≤ 4096 * ((r:ℝ)+1)^5 / ε) :
    log (x^n) ≤ 10^40 * scaleR K ε := by
  have hκ := kappa_one hk
  let y := (2 + kappa K) / ε
  have hy : 2 + kappa K ≤ y :=
    (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (by linarith) hε')
  have hy' : 0 < y := by linarith
  have hlog : 1/2 ≤ log y := by
    have h := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ y by linarith)]
  have h₁ : log ((r:ℝ)+1) ≤ 33 * log 10 + log y := by
    have h := log_le_log (by positivity : 0 < (r:ℝ)+1)
      (show (r:ℝ)+1 ≤ 10^33 * y by linarith)
    rw [log_mul (by positivity) hy'.ne',log_pow] at h
    exact_mod_cast h
  have h₂ : -log ε ≤ log y := by
    rw [← log_inv]
    exact log_le_log (by positivity) (by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith : 1 ≤ 2 + kappa K) hε.le)
  have hu : log x ≤ 12000 * log y := by
    have h := log_le_log hx hx'
    rw [log_div (by positivity) hε.ne',log_mul (by positivity) (by positivity),log_pow] at h
    push_cast at h
    linarith only [h,hlog,h₁,h₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4096),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  rw [log_pow]
  have hn' := (Nat.cast_le.mpr hn).trans hr
  calc
    _ ≤ n * (12000 * log y) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    _ = 12000 * n * log y := by ring
    _ ≤ 10^40 * kappa K * log y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = _ := mul_assoc _ _ _

private lemma div_bound (hε : 0 < ε) (hε' : ε ≤ 1) (r : ℕ) :
    4096 * ((r:ℝ)+1)^5 ≤ 4096 * ((r:ℝ)+1)^5 / ε :=
  (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (by positivity) hε')

/-- One bound for the local count of lifts and its normalized sum. -/
theorem lift_count_cost (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : (r:ℝ) ≤ 10^33 * kappa K) :
    let L := ⌈(256 * ((r:ℝ)+1)^4)^r⌉₊
    1 ≤ L ∧ log L ≤ 10^50 * scaleR K ε := by
  intro L
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have he : (L:ℝ) = (256 * ((r:ℝ)+1)^4)^r := by
    have h : ((↑((256*(r+1)^4)^r : ℕ)):ℝ) = (256 * ((r:ℝ)+1)^4)^r := by push_cast; rfl
    unfold L
    rw [← h,Nat.ceil_natCast]
  have h := log_factor hk hε hε' hr le_rfl
    (show 0 < 256 * ((r:ℝ)+1)^4 by positivity) (le_trans ?_ (div_bound hε hε' r))
  · rw [← he] at h
    exact ⟨hL,by linarith only [h,log_natCast_nonneg L]⟩
  · exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by simp) (by decide))
      (by positivity) (by norm_num)

private lemma scalar_projection_cost (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : (r:ℝ) ≤ 10^33 * kappa K) (hs : s ≤ r)
    {n : ℕ} (hn : 0 < n) (h : (n:ℝ) ≤ (2*((s:ℝ)+1)^3)^s * exp w) :
    log ((n:ℝ) * Projection.projectionFactor r) ≤ w + 10^64 * scaleR K ε := by
  have hq := div_bound hε hε' r
  have hs' : (s:ℝ)+1 ≤ r+1 := by exact_mod_cast Nat.succ_le_succ hs
  have h₁ : log ((2*((s:ℝ)+1)^3)^s) ≤ 10^40 * scaleR K ε := by
    apply log_factor hk hε hε' hr hs (by positivity)
    exact le_trans (mul_le_mul (by norm_num : (2:ℝ) ≤ 4096)
      ((pow_le_pow_left₀ (by positivity) hs' 3).trans (pow_le_pow_right₀ (by simp) (by decide)))
      (by positivity) (by norm_num)) hq
  have hp : 0 < (Projection.projectionFactor r:ℝ) := by unfold Projection.projectionFactor; positivity
  have h₂ : log (Projection.projectionFactor r:ℝ) ≤ 10^40 * scaleR K ε := by
    unfold Projection.projectionFactor
    push_cast
    apply log_factor hk hε hε' hr le_rfl (by positivity)
    have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ r+1 by simp) (by decide : 2 ≤ (5:ℕ))
    refine le_trans ?_ hq
    nlinarith only [h₃, Nat.cast_nonneg (α:=ℝ) r, sq_nonneg (r:ℝ)]
  have h₃ := log_le_log (by positivity) h
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h₃
  rw [log_mul (by positivity) hp.ne']
  linarith only [h₁,h₂,h₃,log_natCast_nonneg (Projection.projectionFactor r)]

/-- The rounded height of each flag step is positive, including when
the first list of relations is empty and the cost is the empty product. -/
theorem projection_cost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {β : Basis (Fin s) ℝ E} {J : Finset (Fin s)}
    (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : (r:ℝ) ≤ 10^33 * kappa K) (hs : s ≤ r)
    (h : (Dual.rounded β J:ℝ) ≤ (2*((s:ℝ)+1)^3)^s * exp w) :
    log ((Dual.rounded β J:ℝ) * Projection.projectionFactor r) ≤
      w + 10^64 * scaleR K ε := by
  apply scalar_projection_cost hk hε hε' hr hs _ h
  exact prod_pos fun i _ => Nat.ceil_pos.mpr (pos_of_mul_pos_left
    (lt_of_lt_of_le zero_lt_one (Dual.height_dual β i)) (norm_nonneg _))

/-- Absorb the cost of covering the projected cluster and the loss of
density when the small pieces were discarded. -/
theorem cluster_cost (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr₀ : 1 ≤ r) (hr : (r:ℝ) ≤ 10^33 * kappa K) (hs : s+d ≤ r)
    {a b t : ℝ} (h : a - b ≤ t - v +
      log ((4096 * ((r:ℝ)+1)^5 / ε)^r) + log (32/ε)) :
    log ((11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) *
      (8*((r:ℝ)+1)+1)^d * boxFactor r) + a - b ≤ t - v + 10^64 * scaleR K ε := by
  have hq := div_bound hε hε' r
  have hr' : 1 ≤ (r:ℝ)+1 := by simp
  have hr₅ := le_self_pow₀ hr' (by decide : (5:ℕ) ≠ 0)
  have hsr : s ≤ r := by omega
  have h₁ := log_factor hk hε hε' hr hsr (by positivity : 0 < 11 * ((r:ℝ)+1))
    (le_trans (by linarith only [hr',hr₅]) hq)
  have h₂ : log (((s:ℝ)+1)^(3*s)) ≤ 10^40 * scaleR K ε := by
    rw [pow_mul]
    apply log_factor hk hε hε' hr hsr (by positivity)
    have h₃ := pow_le_pow_left₀ (by positivity)
      (show (s:ℝ)+1 ≤ r+1 by exact_mod_cast Nat.succ_le_succ hsr) 3
    have h₄ := pow_le_pow_right₀ hr' (by decide : 3 ≤ (5:ℕ))
    linarith only [h₃,h₄,hr',hr₅,hq]
  have h₃ := log_factor hk hε hε' hr (show d ≤ r by omega)
    (by positivity : 0 < 8*((r:ℝ)+1)+1) (le_trans (by linarith only [hr',hr₅]) hq)
  have h₄ : log (boxFactor r:ℝ) ≤ 10^40 * scaleR K ε := by
    unfold boxFactor
    push_cast
    exact log_factor hk hε hε' hr le_rfl (by positivity) (le_trans (by linarith only [hr',hr₅]) hq)
  have h₅ := log_factor hk hε hε' hr le_rfl (by positivity) le_rfl
  have h₆ : log (32/ε) ≤ 10^40 * scaleR K ε := by
    simpa only [pow_one] using log_factor hk hε hε' hr hr₀ (by positivity : 0 < 32/ε)
      (div_le_div_of_nonneg_right (by linarith only [hr',hr₅]) hε.le)
  have hbox : 0 < (boxFactor r:ℝ) := by unfold boxFactor; positivity
  rw [log_mul (by positivity) hbox.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith only [h,h₁,h₂,h₃,h₄,h₅,h₆,log_natCast_nonneg (boxFactor r)]

end Bukh.Rank.Moving
