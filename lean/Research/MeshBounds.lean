import Research.PackingGrid
import Mathlib.Tactic.FieldSimp

/-! Explicit multiplicities for full rectangles and for angular projections. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Real
variable {s r d m e : ℕ} {ε : ℝ}

lemma sqrt_le_rank (r : ℕ) : √(r:ℝ) ≤ r + 1 := by
  nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) r)]

lemma full_bound {Δ ρ : Fin r → ℝ} {L : Fin r → ℕ}
    (hm : 0 < m) (hs : s ≤ r) (hd : d ≤ r)
    (hΔ : ∀ i, 0 < Δ i) (hρ : ∀ i, 0 ≤ ρ i)
    (hL : ∀ i, (m:ℝ)*Δ i ≤ L i)
    (hw : (∏ i, ρ i) ≤ (16 * √r * (s + 1)) ^ s * ((s : ℝ) + 1)^(2*s) *
      2^d * ∏ i, Δ i) :
    (∏ i, 2 * (2*(m:ℝ)*ρ i / L i)) ≤ (256 * ((r:ℝ)+1)^4)^r := by
  have hs' : (s:ℝ) ≤ r := by exact_mod_cast hs
  have h1 : 1 ≤ (r:ℝ)+1 := by simp
  have hΔp : 0 < ∏ i, Δ i := prod_pos fun i _ => hΔ i
  have h₁ : (16 * √r * ((s:ℝ) + 1)) ^ s ≤ (16 * ((r:ℝ)+1)^2)^r := by
    refine (pow_le_pow_left₀ (by positivity) ?_ s).trans
      (pow_le_pow_right₀ (by nlinarith) hs)
    rw [sq, ← mul_assoc]
    gcongr
    exact sqrt_le_rank r
  have h₂ : ((s:ℝ)+1)^(2*s) ≤ (((r:ℝ)+1)^2)^r := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by gcongr) s).trans
      (pow_le_pow_right₀ (by nlinarith) hs)
  have h₃ : (2:ℝ)^d ≤ 2^r := pow_le_pow_right₀ (by norm_num) hd
  calc
    _ ≤ ∏ i, (4 * ρ i / Δ i) := by
      apply prod_le_prod (fun i _ => by have := hρ i; positivity)
      intro i _
      have hi := hΔ i
      have hn : (0:ℝ) < L i := lt_of_lt_of_le (by positivity) (hL i)
      rw [← mul_div_assoc,div_le_div_iff₀ hn hi]
      linarith only [mul_le_mul_of_nonneg_right (hL i) (hρ i)]
    _ = 4^r * ((∏ i, ρ i) / ∏ i, Δ i) := by
      rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_div_assoc]
    _ ≤ 4^r * ((16 * ((r:ℝ)+1)^2)^r * (((r:ℝ)+1)^2)^r * 2^r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hΔp]
      exact hw.trans (by gcongr)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      ring_nf
      gcongr <;> norm_num

lemma marked_bound {n : ℕ} {M P Q : ℝ} (he : 0 < e) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hgrid : (m:ℝ)*(ε/(256*r)) ≤ e) (hr : 1 ≤ r) (hs : s ≤ r) (hn : n ≤ s)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hp : (e:ℝ)^n ≤ M * ((4*m:ℝ)^n * Q))
    (hw : Q * P ≤ (4 * √r * s) ^ n * ((s:ℝ)+1)^(2*s)) :
    P ≤ M * (4096 * ((r:ℝ)+1)^5 / ε)^r := by
  have he' : 0 < (e:ℝ) := by positivity
  have hs' : (s:ℝ) ≤ r := by exact_mod_cast hs
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 ≤ (r:ℝ)+1 := by simp
  have h2 : ((s:ℝ)+1)^(2*s) ≤ (((r:ℝ)+1)^2)^r := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by gcongr) s).trans
      (pow_le_pow_right₀ (by nlinarith) hs)
  let b : ℝ := 4096 * ((r:ℝ)+1)^3 / ε
  have hb : 1 ≤ b := by
    unfold b
    rw [le_div_iff₀ hε]
    linarith [one_le_pow₀ (n:=3) h1]
  have hb' : 4*(m:ℝ)*(4*√r*s) ≤ (e:ℝ)*b := by
    unfold b
    rw [← mul_div_assoc,le_div_iff₀ hε]
    have hpos : (0:ℝ) < 256*r := by linarith
    rw [← mul_div_assoc,div_le_iff₀ hpos] at hgrid
    have h3 : √(r:ℝ) * s ≤ ((r:ℝ)+1)^2 := by
      rw [sq]; exact mul_le_mul (sqrt_le_rank _) (by linarith) (by positivity) (by positivity)
    have h4 := mul_le_mul hgrid h3 (by positivity) (by positivity)
    linarith only [h4,mul_nonneg he'.le (sq_nonneg ((r:ℝ)+1))]
  apply le_of_mul_le_mul_left _ (pow_pos he' n)
  calc
    (e:ℝ)^n * P ≤ M * ((4*m:ℝ)^n * Q) * P := mul_le_mul_of_nonneg_right hp hP
    _ = M * ((4*m:ℝ)^n * (Q * P)) := by ring
    _ ≤ M * ((4*m:ℝ)^n * ((4 * √r * s)^n * ((s:ℝ)+1)^(2*s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) hM
    _ = M * ((4*(m:ℝ)*(4*√r*s))^n * ((s:ℝ)+1)^(2*s)) := by
      rw [mul_pow (4*(m:ℝ)) (4*√r*s),mul_assoc ((4*(m:ℝ))^n)]
    _ ≤ M * (((e:ℝ)*b)^n * (((r:ℝ)+1)^2)^r) := by gcongr
    _ ≤ M * ((e:ℝ)^n * b^r * (((r:ℝ)+1)^2)^r) := by
      rw [mul_pow]
      gcongr
      exact hn.trans hs
    _ = _ := by
      rw [mul_assoc ((e:ℝ)^n),← mul_pow,show b * ((r:ℝ)+1)^2 = 4096*((r:ℝ)+1)^5 / ε by
        unfold b; ring]
      ring

end Bukh.Rank.Moving
