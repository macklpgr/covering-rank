import Research.Definitions

/-! Prefix selection for the rank reductions. All indices start at zero. -/
noncomputable section
namespace Bukh.Prefix
open Finset

def part (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, v i
def seen (c z : ℕ → ℝ) := part (fun i => c i * z i)

variable {n e q : ℕ} {c z : ℕ → ℝ} {a : ℝ}

lemma bound (n : ℕ) {z : ℕ → ℝ} {t : ℝ} (h : ∀ i < n, z i ≤ t) :
    part z n ≤ n*t := by
  simpa only [part, card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range n) z t (fun i hi => h i (mem_range.mp hi))

lemma total (h : q ≤ n) (hc : Monotone c) (hz : ∀ i, 0 ≤ z i) :
    seen c z q + c q * (part z n - part z q) ≤ seen c z n := by
  unfold seen part
  rw [← sum_range_add_sum_Ico z h, ← sum_range_add_sum_Ico (fun i => c i * z i) h,
    add_sub_cancel_left, mul_sum]
  exact add_le_add le_rfl (sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (hc (mem_Ico.mp hi).1) (hz i)))

def value (a : ℝ) (z : ℕ → ℝ) (q : ℕ) := 2 * part z q - (1-a)*q

lemma weighted (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hp : ∀ i ≤ q, value a z i ≤ value a z q) :
    (1-a) * part c q ≤ 2 * seen c z q := by
  have hj (i : ℕ) (hi : i ≤ q) :
      c i * (value a z i - value a z q) ≤ 2 * seen c z i - (1-a) * part c i := by
    induction i with
    | zero =>
      have h0 := mul_nonpos_of_nonneg_of_nonpos (hc0 0) (sub_nonpos.mpr (hp 0 hi))
      simpa [part,seen] using h0
    | succ i ih =>
      have hh := mul_le_mul_of_nonpos_right (hc (Nat.le_succ i))
        (sub_nonpos.mpr (hp (i+1) hi))
      have h := ih (Nat.le_of_succ_le hi)
      simp only [value,seen,part,sum_range_succ,Nat.cast_add,Nat.cast_one] at hh h ⊢
      linarith only [hh,h]
  simpa only [sub_self,mul_zero,sub_nonneg] using hj q le_rfl

lemma small (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hz : ∀ i, 0 ≤ z i) (h : q ≤ n) :
    (part z n - part z q) * part c q ≤ q * seen c z n := by
  have ht := total h hc hz
  have h1 := bound (z:=c) q (t:=c q) (fun i hi => hc hi.le)
  have hn : 0 ≤ seen c z q := sum_nonneg (s := range q) (fun i _ => mul_nonneg (hc0 i) (hz i))
  have hm : part z q ≤ part z n := by
    unfold part
    rw [← sum_range_add_sum_Ico z h]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => hz i))
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hm)
  have h3 := mul_le_mul_of_nonneg_left (show c q * (part z n - part z q) ≤ seen c z n
      by linarith only [ht,hn]) (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [h2,h3]

lemma terminal (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hz : ∀ i, 0 ≤ z i) (hen : e ≤ n)
    (ht : ∀ i ≤ e, (e:ℝ) - i ≤ 4 * (part z n - part z i)) :
    part c e ≤ 4 * seen c z n := by
  have hj (i : ℕ) (hi : i ≤ e) :
      c i * ((e:ℝ) - i - 4 * (part z n - part z i)) ≤ 4 * seen c z i - part c i := by
    induction i with
    | zero =>
      have h0 := mul_nonpos_of_nonneg_of_nonpos (hc0 0) (sub_nonpos.mpr (ht 0 hi))
      simpa [part,seen] using h0
    | succ i ih =>
      have hh := mul_le_mul_of_nonpos_right (hc (Nat.le_succ i))
        (sub_nonpos.mpr (ht (i+1) hi))
      have h := ih (Nat.le_of_succ_le hi)
      simp only [seen,part,sum_range_succ,Nat.cast_add,Nat.cast_one] at hh h ⊢
      linarith only [hh,h]
  linarith only [hj e le_rfl,total hen hc hz]

/-- Either pay for the whole excess at once, or take an inexpensive prefix.
z can be any vector of fractional weights between zero and one. -/
theorem select (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1)
    (he : 0 < e) (hs : (e:ℝ) ≤ 2 * part z n) (ha : 0 < a) (ha' : a ≤ 1/2) :
    (e ≤ n ∧ part c e ≤ 4 * seen c z n) ∨
      ∃ q : ℕ, q ≤ min n e ∧ a*e ≤ 4*(q:ℝ) ∧
        e * (part c q - 2*seen c z q) ≤ 16*a*q*seen c z n := by
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have pos (i : ℕ) : 0 ≤ part c i := sum_nonneg (fun i _ => hc0 i)
  let m := min n e
  obtain ⟨q,hq,hmax⟩ := exists_max_image (range (m+1)) (value a z)
    ⟨0,mem_range.mpr (Nat.succ_pos m)⟩
  have hqm : q ≤ m := Nat.le_of_lt_succ (mem_range.mp hq)
  have hqn := hqm.trans (min_le_left n e)
  by_cases big : value a z q ≤ a*e/2
  · have h : e ≤ n := by
      by_contra! h'
      have hn : n ≤ m := le_min le_rfl h'.le
      have hval := (hmax n (mem_range.mpr (Nat.lt_succ_of_le hn))).trans big
      unfold value at hval
      have hne : (n:ℝ) ≤ e := by exact_mod_cast h'.le
      linarith only [hval,hs,mul_pos ha he',mul_le_mul_of_nonneg_left hne
        (by linarith : 0 ≤ 1-a)]
    refine Or.inl ⟨h,terminal hc hc0 hz h ?_⟩
    intro i hi
    have him : i ≤ m := le_min (hi.trans h) hi
    have hval := (hmax i (mem_range.mpr (Nat.lt_succ_of_le him))).trans big
    unfold value at hval
    have hie : (i:ℝ) ≤ e := by exact_mod_cast hi
    linarith only [hval,hs,mul_le_mul_of_nonneg_left hie (by linarith : 0 ≤ 1-2*a),
      mul_pos ha he']
  have wsz := bound (z:=z) (t:=1) q (fun i _ => hz' i)
  refine Or.inr ⟨q,hqm,?_,?_⟩
  · unfold value at big
    linarith only [big,wsz,mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have hw := weighted hc hc0 (q:=q) (a:=a) (z:=z)
    (fun i hi => hmax i (mem_range.mpr (Nat.lt_succ_of_le (hi.trans hqm))))
  have hbound : e * part c q ≤ 16 * q * seen c z n := by
    have hW : 0 ≤ seen c z n := sum_nonneg (s := range n) (fun i _ => mul_nonneg (hc0 i) (hz i))
    by_cases h : (e:ℝ) ≤ 4*q
    · have hm : seen c z q ≤ seen c z n := by
        unfold seen part
        rw [← sum_range_add_sum_Ico (fun i => c i*z i) hqn]
        exact le_add_of_nonneg_right (sum_nonneg (fun i _ => mul_nonneg (hc0 i) (hz i)))
      have hu : part c q ≤ 4*seen c z n := by
        linarith only [hw,hm,mul_le_mul_of_nonneg_right ha' (pos q)]
      linarith only [mul_le_mul_of_nonneg_left hu he'.le,mul_le_mul_of_nonneg_right h hW]
    · have ht : (e:ℝ) ≤ 4*(part z n - part z q) := by linarith only [h,wsz,hs]
      linarith only [mul_le_mul_of_nonneg_right ht (pos q),small hc hc0 hz hqn,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hW]
  linarith only [mul_le_mul_of_nonneg_left hw he'.le,mul_le_mul_of_nonneg_left hbound ha.le]

end Bukh.Prefix

namespace Bukh.Prefix
open Real
variable {e₀ T₀ R a h : ℝ}

/-- Positive excess e and total budget T along a series of nonterminal steps. -/
inductive Path (e₀ T₀ R a : ℝ) : ℕ → ℝ → ℝ → Prop where
  | start : 0 < e₀ → Path e₀ T₀ R a 0 e₀ T₀
  | step {m : ℕ} {e T e' T' q : ℝ} : Path e₀ T₀ R a m e T →
      0 < e' → e' ≤ e - q → a*e ≤ 4*q →
      T' ≤ (T+R)*(1+16*a*(q/e)) → Path e₀ T₀ R a (m+1) e' T'

theorem telescope {m : ℕ} {e T : ℝ} (p : Path e₀ T₀ R a m e T)
    (ht : 0 ≤ T₀) (hr : 0 ≤ R) (ha : 0 < a) :
    0 < e ∧ m*a/4 ≤ log e₀ - log e ∧
    T ≤ (T₀ + m*R)*exp (16*a*(log e₀ - log e)) := by
  induction p with
  | start he => simp [he]
  | @step m x y x' y' q _ hx' hs hq hb ih =>
    obtain ⟨hx,hsteps,hy⟩ := ih
    have h1 : a/4 ≤ q/x := (le_div_iff₀ hx).mpr (by linarith only [hq])
    have h2 : q/x ≤ log x - log x' := by
      have h := log_le_sub_one_of_pos (div_pos hx' hx)
      rw [log_div hx'.ne' hx.ne'] at h
      have hh : x'/x + q/x ≤ 1 := by
        rw [← add_div,div_le_iff₀ hx]
        linarith only [hs]
      linarith only [hh,h]
    refine ⟨hx',?_,hb.trans ?_⟩
    · push_cast
      linarith only [h1,h2,hsteps]
    have hx0 : 0 ≤ log e₀ - log x := le_trans (by positivity) hsteps
    have hx1 : 1 ≤ exp (16*a*(log e₀-log x)) := one_le_exp_iff.mpr (by positivity)
    have hy' : y+R ≤ (T₀+((m+1:ℕ):ℝ)*R)*exp (16*a*(log e₀-log x)) := by
      push_cast
      linarith only [hy,mul_le_mul_of_nonneg_left hx1 hr]
    have hp : 0 < q/x := lt_of_lt_of_le (by positivity) h1
    have h3 : 1+16*a*(q/x) ≤ exp (16*a*(log x - log x')) := by
      rw [add_comm]
      exact (add_one_le_exp _).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
    refine (mul_le_mul hy' h3 (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc,← exp_add]
    congr 2
    ring

theorem bounded {m : ℕ} {e T : ℝ} (p : Path e₀ T₀ R a m e T)
    (ht : 0 ≤ T₀) (hr : 0 ≤ R) (ha : 0 < a)
    (hh : 0 < h) (he : h ≤ e) (horizon : 16*a*(log e₀ - log h) ≤ 1) :
    (m:ℝ)*a^2 ≤ 1/4 ∧ T ≤ (T₀+m*R)*exp 1 := by
  obtain ⟨_,hst,hT⟩ := telescope p ht hr ha
  have hle : log e₀ - log e ≤ log e₀ - log h := sub_le_sub_left (log_le_log hh he) _
  have he' := (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 16*a)).trans horizon
  refine ⟨?_,hT.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (by positivity))⟩
  linarith only [mul_le_mul_of_nonneg_left hst ha.le,he']

end Bukh.Prefix
