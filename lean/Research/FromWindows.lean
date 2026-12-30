import Research.Savings

/-! The remaining hypotheses, before the finite-set reductions. -/
noncomputable section
namespace Bukh.Rank
open Real Prefix
variable {G : Type} [AddCommGroup G] {A : Finset G} {C D K ε : ℝ} {h : ℕ}

def Start (A : Finset G) (K ε C D : ℝ) : Prop :=
  ∃ (T P : Finset G) (r : ℕ), Covers A T P ∧ ProperBox P r 1 ∧
    (r:ℝ) ≤ D * kappa K ∧ Cost A T P ≤ C * scaleR K ε

/-- Only boxes above the stopping rank and below the cost cap need windows. -/
def WindowEstimates (A : Finset G) (K ε C D : ℝ) (h : ℕ) : Prop :=
  let j := target K ε
  let R := C * scaleR K ε
  ∀ (T P : Finset G) (r : ℕ), Covers A T P → ProperBox P r 1 →
    h < r-j → ((r-j:ℕ):ℝ) ≤ D * kappa K →
    Cost A T P ≤ cap R (rate C (factor K h)) → Windows A T P r (r-j) K R

lemma kappa_one (hk : 2 ≤ K) : 1 ≤ kappa K := by
  unfold kappa
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),one_mul]
  exact log_le_log (by norm_num) hk

lemma allowance (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hh : (h:ℝ) ≤ kappa K) (hC : 72 ≤ C) :
    1 ≤ target K ε + h ∧ ((target K ε+h:ℕ):ℝ)*log 12 ≤ C * scaleR K ε := by
  have hk' := kappa_one hk
  have hu : (target K ε:ℝ) ≤ kappa K + ε := Nat.floor_le (by linarith)
  have hl : 1 ≤ target K ε := Nat.le_floor (by push_cast; linarith)
  have h2 : 1/2 ≤ log 2 := by
    have := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at this
    linarith
  have hb : 1/2 ≤ log ((2+kappa K)/ε) :=
    h2.trans (log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith)))
  have hs : kappa K * (1/2) ≤ scaleR K ε := mul_le_mul_of_nonneg_left hb (by linarith)
  have hmul := mul_le_mul hC hs (by linarith : 0 ≤ kappa K*(1/2)) (by linarith)
  refine ⟨by omega,?_⟩
  push_cast
  have hu' : (target K ε:ℝ) + h ≤ 3*kappa K := by linarith
  have hl' : log 12 ≤ 11 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  exact (mul_le_mul hu' hl' (log_nonneg (by norm_num)) (by linarith)).trans (by linarith)

lemma start_horizon (hk : 2 ≤ K) (hh : (h:ℝ) ≤ kappa K) (hd : 2 ≤ D)
    (hc : D ≤ C) {e : ℕ} (he : (e:ℝ) ≤ D*kappa K) :
    log e - log (h+1:ℝ) ≤ C * factor K h := by
  have hk' := kappa_one hk
  have hd' : 0 < D := by linarith
  have hp : 0 < kappa K := by linarith
  have hm : log e ≤ log (D*(2+kappa K)) := by
    by_cases h0 : e = 0
    · rw [h0,Nat.cast_zero,log_zero]
      exact log_nonneg (by nlinarith)
    · exact log_le_log (by positivity) (he.trans (by nlinarith))
  have hlog := log_nonneg ((le_div_iff₀ (by positivity : (0:ℝ) < 1+h)).mpr
    (by linarith : 1*(1+(h:ℝ)) ≤ 2+kappa K))
  have hh' := mul_le_mul_of_nonneg_right (show 1 ≤ C by linarith) hlog
  rw [log_mul hd'.ne' (by positivity)] at hm
  unfold factor
  rw [log_div (by positivity) (by positivity)] at hh' ⊢
  rw [add_comm (h:ℝ)]
  linarith [log_le_sub_one_of_pos hd']

/-- Derive all three clauses of the original interface. No normalization
hypothesis, numerical step bound or estimate on total marked cost is required. -/
theorem inputs_of_windows (hC : 72 ≤ C) (hD : 2 ≤ D) (hd : D ≤ C)
    (start : ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 → Start A K ε C D)
    (windows : ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 →
      ∀ h : ℕ, (h:ℝ) ≤ kappa K → WindowEstimates A K ε C D h) :
    Inputs C := by
  refine ⟨D,hD,?_⟩
  intro G inst A ha K ε hk hK hε hε' h m hh hm
  dsimp only
  refine ⟨?_,?_,?_⟩
  · obtain ⟨T,P,r,hc,hp,hr,hv⟩ := start G A ha K ε hk hK hε hε'
    have he : ((r-target K ε:ℕ):ℝ) ≤ D*kappa K :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hr
    exact ⟨_,⟨he,T,P,r,hc,hp,rfl,hv⟩,start_horizon hk hh hD hd he⟩
  · rintro e V he hV ⟨hb,T,P,r,hc,hp,rfl,hv⟩
    have hw := windows G A ha K ε hk hK hε hε' h hh T P r hc hp he hb (hv.trans hV)
    exact savings_of_windows ha hk hK hc rfl (by omega) hb hv hw
  · rintro e V he ⟨_,hs⟩
    obtain ⟨hb,hl⟩ := allowance hk hε hε' hh hC
    exact goal_mono (normalize_state ha hs (by omega) hb hm) (by linarith)

/-- The general parameter statement, conditional on the initial box and
the two window-mass estimates. -/
theorem rank_of_windows (hC : 72 ≤ C) (hD : 2 ≤ D) (hd : D ≤ C)
    (start : ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 → Start A K ε C D)
    (windows : ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 →
      ∀ h : ℕ, (h:ℝ) ≤ kappa K → WindowEstimates A K ε C D h) :
    RankBound :=
  rank_of_inputs (by linarith : 1 ≤ C) (inputs_of_windows hC hD hd start windows)

end Bukh.Rank
