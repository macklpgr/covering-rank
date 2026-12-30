import Research.Cells
import ConvexCovers.Starting

/-! Transfer the proved convex cover at the pinned revision. -/
noncomputable section
namespace Bukh.Rank
open Real
variable {G : Type} [AddCommGroup G] {A : Finset G} {K ε C : ℝ}

theorem companion_cover (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K) :
    CompanionCover A K (10^32) := by
  obtain ⟨r,B,φ,H,hf,T,hc,hi,hr,ht,hp⟩ := Bukh.starting_cover ha hk hK
  let v : Grid r →+ (Fin r → ℝ) :=
    AddMonoidHom.mk' realVec (by intro x y; ext i; simp [realVec])
  let Q : Inner.Body (Grid r) (Fin r → ℝ) :=
    ⟨v,B.region,B.convex,B.zero,fun _ hx => B.symm hx,B.points,B.mem⟩
  exact ⟨r,Q,φ,H,hf,T,fun _ _ => rfl,hc,hi,hr,by simpa [scaleR,kappa] using ht,
    by simpa [scaleR,kappa,Q] using hp⟩

/-- The starting cover is now a theorem for every finite nonempty set of
small doubling. No properness or covering hypothesis on A. -/
theorem starting_box (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K) :
    Start A K 1 (10^66) (10^32) :=
  start_of_companion ha hk zero_lt_one le_rfl (by norm_num) (by norm_num)
    (companion_cover ha hk hK)

/-- Unconditional logarithmic rank. The coefficient 10^32 is inherited
from the convex cover. The sharp coefficient still needs the windows. -/
theorem logarithmic_rank (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K)
    (m : ℕ) (hm : 1 ≤ m) :
    Goal A ⌊10^32 * kappa K⌋₊ m (10^67 * scaleR K 1) := by
  obtain ⟨T,P,r,hc,hp,hr,hv⟩ := starting_box ha hk hK
  let b := ⌊10^32 * kappa K⌋₊
  have h1 := kappa_one hk
  have h2 : 1 ≤ b := Nat.le_floor (by push_cast; linarith)
  have hs : State A b 0 (10^66 * scaleR K 1) :=
    ⟨T,P,r,hc,hp,Nat.sub_eq_zero_of_le (Nat.le_floor hr),hv⟩
  apply goal_mono (normalize_state ha hs (show b+0 ≤ b by omega) h2 hm)
  have hl : 1/2 ≤ log (2+kappa K) := by
    have h := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2+kappa K by linarith)]
  have h3 : (b:ℝ) ≤ 10^32 * kappa K := Nat.floor_le (by linarith)
  have h4 : log 12 ≤ 11 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have h5 := mul_le_mul h3 h4 (log_nonneg (by norm_num)) (by linarith)
  rw [scaleR,div_one]
  linarith only [h1,h5,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ kappa K)]

/-- The general rank and translate exponents now depend only on the
moving-window estimates. -/
theorem rank_of_moving_windows (hc : 10^66 ≤ C) (hw : MovingWindows C (10^32)) :
    RankBound :=
  rank_of_cells (by norm_num : (2:ℝ) ≤ 10^32) (by convert hc using 1; norm_num)
    (fun _ _ A ha _ hk hK => companion_cover ha hk hK) hw

end Bukh.Rank
