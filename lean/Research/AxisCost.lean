import Research.FromWindows
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Scalar estimates for the projected-fibre bound. The box ratio can
be exponentially large. Its logarithm is polynomial in (2+κ)/ε, so
taking the logarithm once more gives the required cost per axis. -/

noncomputable section
namespace Bukh.Rank
open Finset Real Prefix

variable {G : Type} [AddCommGroup G] {A T P : Finset G}
  {K ε X : ℝ} {r L h : ℕ}

namespace Axis

private lemma cap_bound (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hh : (h:ℝ) ≤ kappa K) (hx : X = (2+kappa K)/ε) :
    cap (10^66 * scaleR K ε) (rate (10^66) (factor K h)) ≤ 10^203 * X^4 := by
  have hk' := kappa_one hk
  have hxk : 2+kappa K ≤ X := by
    rw [hx]
    exact le_div_self (by linarith) hε hε'
  have hx' : 0 < X := by linarith
  have hf : 1 ≤ factor K h := le_add_of_nonneg_right
    (log_nonneg ((le_div_iff₀ (by positivity : (0:ℝ) < 1+h)).mpr (by linarith)))
  have hfu : factor K h ≤ X := by
    have hu : (2+kappa K)/(1+h) ≤ X := le_trans
      (div_le_self (by linarith) (by simp)) hxk
    have hp : 0 < (2+kappa K)/(1+h) := div_pos (by linarith) (by positivity)
    unfold factor
    linarith only [hu,log_le_sub_one_of_pos hp]
  have hs : 0 ≤ scaleR K ε := by
    rw [scaleR,← hx]
    exact mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hsu : scaleR K ε ≤ X^2 := by
    rw [scaleR,← hx,sq]
    exact mul_le_mul (by linarith) (by linarith [log_le_sub_one_of_pos hx'])
      (log_nonneg (by linarith)) hx'.le
  have hb := budget (by norm_num : (1:ℝ) ≤ 10^66) hs hf
  have hc : constant (10^66) ≤ 10^203 := by
    unfold constant
    linarith only [exp_one_lt_three]
  have hu := mul_le_mul (mul_le_mul hc hsu hs (by positivity))
    (pow_le_pow_left₀ (by linarith) hfu 2) (sq_nonneg _) (by positivity)
  rw [mul_assoc (10^203) (X^2),← pow_add] at hu
  have hnon : 0 ≤ cap (10^66 * scaleR K ε) (rate (10^66) (factor K h)) := by
    have H := mul_nonneg (by positivity : (0:ℝ) ≤ 10^66) hs
    exact mul_nonneg (add_nonneg H (div_nonneg H (mul_nonneg (by norm_num)
      (sq_nonneg _)))) (exp_pos _).le
  exact le_trans (by linarith only [hs,hnon]) (hb.trans hu)

private lemma ratio_log (ha : A.Nonempty) (hc : Covers A T P)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hL : 1 ≤ L) :
    let R := (T.card * L)^r * ⌈32 * (T.card:ℝ) * P.card / (ε * A.card)⌉₊
    log R ≤ r * (log T.card + log L) + (63 + densityCost A T P - log ε) := by
  let u := 32 * (T.card:ℝ) * P.card / (ε * A.card)
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  obtain ⟨ht,hp⟩ := card_pos_of_cover ha hc
  have hu : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    have h : (A.card:ℝ) ≤ T.card * (P.card:ℝ) := by exact_mod_cast cover_card hc
    linarith only [h,ha',mul_le_mul_of_nonneg_right hε' ha'.le]
  have hn : 0 < (⌈u⌉₊:ℝ) := by linarith only [hu,Nat.le_ceil u]
  have hceil : (⌈u⌉₊:ℝ) ≤ 64 * T.card * P.card / (ε * A.card) := by
    refine le_trans (b:=2*u) (by linarith only [hu,Nat.ceil_lt_add_one (by linarith : 0 ≤ u)]) ?_
    unfold u
    exact le_of_eq (by ring)
  have hb := log_le_log hn hceil
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hp.ne',
    log_mul (by positivity) ht.ne',log_mul hε.ne' ha'.ne'] at hb
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  change log (↑((T.card * L)^r * ⌈u⌉₊):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,log_mul (by positivity) hn.ne',log_pow,
    log_mul ht.ne' hL'.ne',densityCost]
  linarith only [hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]

private lemma half_log_two : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
  rw [log_inv] at this
  linarith

private lemma log_scales {R : ℕ} (hx : 2 ≤ X) (hr : log R ≤ 10^238 * X^5) :
    log (↑(2*(Nat.log 2 R + 1)):ℝ) ≤ 5000 * log X := by
  have hx' : 0 < X := by linarith
  have hlo : 1/2 ≤ log X :=
    half_log_two.trans (log_le_log (by norm_num) hx)
  have hn : (Nat.log 2 R:ℝ) ≤ 2 * log R := by
    by_cases h : R = 0
    · simp [h]
    have hp : (2:ℝ)^Nat.log 2 R ≤ R := by exact_mod_cast Nat.pow_log_le_self 2 h
    have hh := log_le_log (by positivity) hp
    rw [log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left half_log_two
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 R))]
  have hnum : (↑(2*(Nat.log 2 R + 1)):ℝ) ≤ 10^240 * X^5 := by
    push_cast
    linarith only [hn,hr,one_le_pow₀ (by linarith : 1 ≤ X) (n:=5)]
  have hb := log_le_log (by positivity) hnum
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hb
  push_cast at hb ⊢
  linarith only [hb,hlo,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

private lemma side_log (ha : A.Nonempty) (hc : Covers A T P) (hk : 2 ≤ K)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hh : (h:ℝ) ≤ kappa K)
    (hr : (r:ℝ) ≤ 10^33 * kappa K)
    (hcap : Cost A T P ≤ cap (10^66 * scaleR K ε) (rate (10^66) (factor K h)))
    (hL : 1 ≤ L) (hlog : log L ≤ 10^50 * scaleR K ε) :
    let R := (T.card * L)^r * ⌈32 * (T.card:ℝ) * P.card / (ε * A.card)⌉₊
    log (↑(2*(Nat.log 2 R + 1)):ℝ) ≤ 5000 * log ((2+kappa K)/ε) := by
  let X := (2+kappa K)/ε
  have hk' := kappa_one hk
  have hxk : 2+kappa K ≤ X := le_div_self (by linarith) hε hε'
  have hx : 2 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hxl : 1 ≤ X := by linarith
  have hX₁ : X ≤ X^5 := le_self_pow₀ hxl (by decide)
  have hX₂ : X^2 ≤ X^4 := pow_le_pow_right₀ hxl (by decide)
  have hX₄ : X^4 ≤ X^5 := pow_le_pow_right₀ hxl (by decide)
  have he : -log ε ≤ X := by
    have hv : 0 ≤ log (2+kappa K) := log_nonneg (by linarith)
    have hu := log_le_sub_one_of_pos hx'
    have heq : log X = log (2+kappa K) - log ε := log_div (by linarith) hε.ne'
    linarith only [hu,hv,heq]
  have hs : scaleR K ε ≤ X^2 := by
    rw [sq]
    exact mul_le_mul (by linarith : kappa K ≤ X)
      (by linarith [log_le_sub_one_of_pos hx'] : log X ≤ X)
      (log_nonneg hxl) hx'.le
  have hb := hcap.trans (cap_bound hk hε hε' hh (show X = _ from rfl))
  obtain ⟨hsplit,hd⟩ := cost_split ha hc
  have ht : log T.card + log L ≤ 10^204 * X^4 := by
    linarith only [hb,hsplit,hd,hlog,hs,hX₂,pow_nonneg hx'.le 4]
  have hru : (r:ℝ) ≤ 10^33 * X := by linarith
  have hprod := mul_le_mul hru ht
    (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (by positivity)
  apply log_scales hx
  apply (ratio_log ha hc hε hε' hL).trans
  linarith only [hb,hsplit,log_natCast_nonneg T.card,hprod,he,hx,hX₁,hX₄]

end Axis

/-- The cost required by the first-list estimate at every visited
cover. The multiplicity bound L pays only through its logarithm. -/
theorem axis_cost (ha : A.Nonempty) (hc : Covers A T P) (hk : 2 ≤ K)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hh : (h:ℝ) ≤ kappa K)
    (hr : (r:ℝ) ≤ 10^33 * kappa K)
    (hcap : Cost A T P ≤ cap (10^66 * scaleR K ε) (rate (10^66) (factor K h)))
    (hL : 1 ≤ L) (hlog : log L ≤ 10^50 * scaleR K ε) :
    let R := (T.card * L)^r * ⌈32 * (T.card:ℝ) * P.card / (ε * A.card)⌉₊
    (↑((2*(Nat.log 2 R + 1))^r) : ℝ) * L ≤
      ε / (32 * 2^r) * exp (10^64 * scaleR K ε) := by
  have hk' := kappa_one hk
  have hk0 : 0 < kappa K := by linarith
  have hx : 2 ≤ (2+kappa K)/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlo := Axis.half_log_two.trans (log_le_log (by norm_num) hx)
  have hsl : kappa K * (1/2) ≤ scaleR K ε := mul_le_mul_of_nonneg_left hlo hk0.le
  have hlogε : -log ε ≤ scaleR K ε := by
    have hv : 0 ≤ log (2+kappa K) := log_nonneg (by linarith)
    have h := le_mul_of_one_le_left (show 0 ≤ log ((2+kappa K)/ε) by linarith) hk'
    rw [scaleR,log_div (by positivity) hε.ne']
    rw [log_div (by positivity) hε.ne'] at h
    linarith
  have hlog₂ : (r:ℝ) * log 2 ≤ r :=
    (mul_le_mul_of_nonneg_left
      (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      (Nat.cast_nonneg (α:=ℝ) r)).trans_eq (mul_one _)
  have htop := Axis.side_log ha hc hk hε hε' hh hr hcap hL hlog
  have hprod := mul_le_mul hr htop (log_natCast_nonneg _) (by positivity)
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  dsimp only
  rw [Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) hp.ne',log_pow,log_mul (by positivity) (by positivity),
    log_exp,log_div hε.ne' (by positivity),log_mul (by positivity) (by positivity),log_pow]
  unfold scaleR at *
  linarith only [hprod,hlog,hsl,hk',hr,hlog₂,hlogε,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

end Bukh.Rank
