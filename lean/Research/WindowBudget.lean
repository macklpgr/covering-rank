import Research.Cells

/-! A common allowance for the two lists on every state reached by the iteration. -/
noncomputable section
namespace Bukh.Rank.Moving
open Real
variable {K ε : ℝ} {r h : ℕ}

lemma visited_rank (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (he : h < r - target K ε)
    (he' : ((r - target K ε : ℕ):ℝ) ≤ 10^32 * kappa K) :
    1 ≤ r ∧ (r:ℝ) ≤ 10^33 * kappa K := by
  have hκ := kappa_one hk
  have hj : (target K ε:ℝ) ≤ kappa K + ε := Nat.floor_le (by linarith)
  rw [Nat.cast_sub (by omega : target K ε ≤ r)] at he'
  exact ⟨by omega,by linarith⟩

lemma window_budget (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : (r:ℝ) ≤ 10^33 * kappa K) :
    0 ≤ 10^64 * scaleR K ε ∧
    3 * (10^64 * scaleR K ε) + 2*(log K + r*log 6) ≤ 10^66 * scaleR K ε := by
  have hκ := kappa_one hk
  have h2 : 1/2 ≤ log 2 := by
    have hl := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at hl
    linarith
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h6 : log 6 ≤ 5 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have hl := h2.trans (log_le_log (by norm_num)
    ((le_div_iff₀ hε).mpr (by linarith : 2*ε ≤ 2+kappa K)))
  have hs : kappa K * (1/2) ≤ scaleR K ε := mul_le_mul_of_nonneg_left hl (by linarith)
  have hk' : log K ≤ kappa K := by
    calc
      log K = kappa K * log 2 := (div_mul_cancel₀ _ (by linarith : log 2 ≠ 0)).symm
      _ ≤ _ := mul_le_of_le_one_right (by linarith) h2'
  have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α:=ℝ) r)
  constructor <;> linarith

end Bukh.Rank.Moving
