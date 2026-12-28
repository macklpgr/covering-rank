import Research.Prefix

/-! The iteration, including its stopping rule. The predicate ok is instantiated
by existence of an actual box cover in Research.Rank. -/
noncomputable section
namespace Bukh.Prefix
open Real Finset

def cap (R a : ℝ) := (R + R/(4*a^2))*exp 1

/-- A list supplied by the two geometric reductions. -/
def Savings (ok : ℕ → ℝ → Prop) (R : ℝ) (e : ℕ) (V : ℝ) : Prop :=
  ∃ (n : ℕ) (c z : ℕ → ℝ), Monotone c ∧ (∀ i, 0 ≤ c i) ∧
    (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) ∧ (e:ℝ) ≤ 2 * part z n ∧
    seen c z n ≤ V+R ∧
    ∀ q : ℕ, 0 < q → q ≤ min n e →
      ∃ (e' : ℕ) (V' : ℝ), ok e' V' ∧ e'+q ≤ e ∧
        V' ≤ V+R+(part c q - 2*seen c z q)

variable {ok : ℕ → ℝ → Prop} {R a : ℝ} {h e₀ : ℕ}

theorem finish (hr : 0 ≤ R) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hstart : ok e₀ R) (horizon : 16*a*(log e₀ - log (h+1:ℝ)) ≤ 1)
    (moves : ∀ e V, h < e → V ≤ cap R a → ok e V → Savings ok R e V) :
    ∃ e V, e ≤ h ∧ V ≤ 9 * (cap R a + R) ∧ ok e V := by
  have hcap : 0 ≤ cap R a := by unfold cap; positivity
  by_cases h0 : e₀ ≤ h
  · exact ⟨e₀,R,h0,by linarith,hstart⟩
  suffices aux : ∀ (e : ℕ) (V : ℝ) (m : ℕ), h < e → ok e V →
      Path e₀ R R a m e V → ∃ e V, e ≤ h ∧ V ≤ 9*(cap R a + R) ∧ ok e V by
    have hpos : (0:ℝ) < e₀ := by exact_mod_cast (show 0 < e₀ by omega)
    exact aux e₀ R 0 (by omega) hstart (.start hpos)
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro V m hlt hok p
    have he : 0 < e := by omega
    have he' : (0:ℝ) < e := by exact_mod_cast he
    have hle : (h:ℝ)+1 ≤ e := by exact_mod_cast hlt
    obtain ⟨hm,hV⟩ := bounded p hr hr ha (by positivity) hle horizon
    have hV' : V ≤ cap R a := by
      have hmr : m * R ≤ R / (4*a^2) := by
        rw [le_div_iff₀ (by positivity : 0 < 4*a^2)]
        linarith only [mul_le_mul_of_nonneg_right hm hr]
      exact hV.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hmr) (exp_pos _).le)
    obtain ⟨n,c,z,hc,hc0,hz,hz',hs,hw,reduce⟩ := moves e V hlt hV' hok
    rcases select hc hc0 hz hz' he hs ha ha' with ⟨hne,ht⟩|⟨q,hq,haq,hb⟩
    · obtain ⟨f,U,hU,hf,hu⟩ := reduce e he (le_min hne le_rfl)
      have hseen : 0 ≤ seen c z e := sum_nonneg (s:=range e)
        (fun i _ => mul_nonneg (hc0 i) (hz i))
      exact ⟨f,U,by omega,by linarith only [hu,ht,hw,hseen,hV',hr,hcap],hU⟩
    · have hq0 : 0 < q := by
        have : (0:ℝ) < q := by linarith only [haq,mul_pos ha he']
        exact_mod_cast this
      obtain ⟨f,U,hU,hf,hu⟩ := reduce q hq0 hq
      have hstep : U ≤ (V+R)*(1+16*a*(q/e)) := by
        have hh := hb.trans (mul_le_mul_of_nonneg_left hw (by positivity))
        apply hu.trans
        rw [mul_add,mul_one]
        apply add_le_add le_rfl
        rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ he']
        linarith only [hh]
      by_cases hf' : f ≤ h
      · have hqe : (q:ℝ) / e ≤ 1 := (div_le_one he').mpr
          (by exact_mod_cast hq.trans (min_le_right n e))
        have hzq : 1+16*a*((q:ℝ)/e) ≤ 9 := by
          linarith only [mul_le_mul_of_nonneg_left hqe ha.le,ha']
        refine ⟨f,U,hf',hstep.trans ?_,hU⟩
        rw [mul_comm 9]
        exact mul_le_mul (add_le_add hV' le_rfl) hzq (by positivity) (by positivity)
      have hf0 : (0:ℝ) < f := by exact_mod_cast (show 0 < f by omega)
      have hfe : (f:ℝ) ≤ e - q := le_sub_iff_add_le.mpr (by exact_mod_cast hf)
      exact ih f (by omega) U (m+1) (by omega) hU (.step p hf0 hfe haq hstep)

end Bukh.Prefix
