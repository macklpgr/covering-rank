import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators

/-! A single mesh works for all coordinates. The two extra output cells
per axis cost at most the prescribed exponential factor. -/

noncomputable section
namespace Bukh.Rank.Moving
open Finset Real
open scoped Classical
variable {r : ℕ} {L : Fin r → ℕ} {τ : ℝ}

lemma incidence_scale (hL : ∀ i, 0 < L i) (hl : ∀ i, (r:ℝ) ≤ (L i:ℝ) * τ)
    (hr : 0 < r) :
    (↑(∏ i, (2*L i+2)):ℝ) * ((∏ i, (L i:ℝ))⁻¹ * exp (-τ)) ≤ 2^r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h (i : Fin r) : (2:ℝ)*L i + 2 ≤ 2 * (L i:ℝ) * exp (τ / r) := by
    have hi : 0 < (L i:ℝ) := by exact_mod_cast hL i
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (τ / r)) (by positivity))
    field_simp
    linarith only [hl i]
  have hh := prod_le_prod (s:=univ) (fun i _ => show (0:ℝ) ≤ 2*L i + 2 by positivity)
    (fun i _ => h i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul,mul_div_cancel₀ _ hr'.ne'] at hh
  push_cast
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  have hv : (∏ i, (L i:ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hL i).ne'
  rw [Real.exp_neg]
  field_simp

theorem mesh_scale (Δ : Fin r → ℝ) {ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (hΔ : ∀ i, 0 < Δ i) :
    let η := ε / (256*r)
    let τ := ε / 64
    ∃ (m e : ℕ) (L : Fin r → ℕ), 0 < m ∧ 0 < e ∧ (m:ℝ)*η ≤ e ∧
      (e:ℝ) ≤ 2*m*η ∧ (∀ i, 0 < L i) ∧ (∀ i, (m:ℝ)*Δ i ≤ L i) ∧
      (∀ i, (L i:ℝ) ≤ 2*m*Δ i) ∧
      (↑(∏ i, (2*L i+2)):ℝ) * ((∏ i, (L i:ℝ))⁻¹ * exp (-τ)) ≤ 2^r := by
  intro η τ
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hη : 0 < η := by unfold η; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  let b (i : Fin r) := (1 + r / τ) / Δ i
  have hb (i : Fin r) : 0 < b i := div_pos (by positivity) (hΔ i)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η + ∑ i, b i)
  have hmη : 1 / η ≤ m := (le_add_of_nonneg_right (sum_nonneg fun i _ => (hb i).le)).trans hm.le
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hmη
  have h1 : 1 ≤ m * η := (div_le_iff₀ hη).mp hmη
  have he : ∀ i, 1 + r / τ ≤ m * Δ i := by
    intro i
    apply (div_le_iff₀ (hΔ i)).mp
    exact (single_le_sum (f:=b) (fun j _ => (hb j).le) (mem_univ i)).trans
      ((le_add_of_nonneg_left (by positivity)).trans hm.le)
  let L := fun i => ⌈(m:ℝ)*Δ i⌉₊
  have hl (i : Fin r) : (m:ℝ)*Δ i ≤ L i := Nat.le_ceil _
  have hp (i : Fin r) : 0 < L i := Nat.ceil_pos.mpr (mul_pos hm' (hΔ i))
  refine ⟨m,⌈m*η⌉₊,L,by exact_mod_cast hm',Nat.ceil_pos.mpr (by positivity),
    Nat.le_ceil _,?_,hp,hl,?_,incidence_scale hp ?_ hr⟩
  · linarith only [Nat.ceil_lt_add_one (show 0 ≤ m*η by positivity), h1]
  · intro i
    have hi : 1 ≤ m * Δ i := (le_add_of_nonneg_right (by positivity)).trans (he i)
    unfold L
    linarith only [Nat.ceil_lt_add_one (mul_pos hm' (hΔ i)).le, hi]
  · intro i
    exact (div_le_iff₀ hτ).mp ((le_add_of_nonneg_left zero_le_one).trans ((he i).trans (hl i)))

end Bukh.Rank.Moving
