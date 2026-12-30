import Research.Fibres
import Research.Small

/-! Conversion of the fibre and cluster estimates into both signed savings.
The witnesses below describe subsets of A. The cover of all of A,
the marked-cost bound and the drop in excess are conclusions. -/

noncomputable section
namespace Bukh.Rank
open Finset Real Prefix
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {A B T P M Q : Finset G} {r d q : ℕ}

def densityCost (A T P : Finset G) : ℝ := log T.card + log P.card - log A.card

lemma card_pos_of_cover (ha : A.Nonempty) (hc : Covers A T P) :
    0 < (T.card:ℝ) ∧ 0 < (P.card:ℝ) := by
  have h := (card_pos.mpr ha).trans_le (cover_card hc)
  exact ⟨by exact_mod_cast Nat.pos_of_mul_pos_right h,by exact_mod_cast Nat.pos_of_mul_pos_left h⟩

lemma cost_split (ha : A.Nonempty) (hc : Covers A T P) :
    Cost A T P = densityCost A T P + log T.card ∧ 0 ≤ densityCost A T P := by
  obtain ⟨ht,hp⟩ := card_pos_of_cover ha hc
  have h : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  rw [Cost, log_div (by positivity) h.ne', log_mul ht.ne' hp.ne', densityCost]
  refine ⟨rfl,sub_nonneg.mpr ?_⟩
  rw [← log_mul ht.ne' hp.ne']
  exact log_le_log h (by exact_mod_cast cover_card hc)

/-- The price of promoting a cover of B to a cover of A. -/
theorem promote {K : ℝ} (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K)
    (hb : B.Nonempty) (hba : B ⊆ A) (hc : Covers B M Q)
    (hp : ProperBox Q d 1) (hd : d ≤ r) :
    ∃ S : Finset G, Covers A S Q ∧
      log S.card ≤ log M.card + log A.card - log B.card + (log K + r * log 6) := by
  classical
  obtain ⟨S,hs,hcnt⟩ := prefix_ruzsa hb hba hc hp
  have hM := (card_pos_of_cover hb hc).1
  have hS := (card_pos_of_cover ha hs).1
  have hB : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hK' : 0 < K := by linarith
  rw [doubling_eq,div_le_iff₀ hA] at hK
  have hi : (S.card:ℝ)*B.card ≤ (K*A.card)*M.card*6^r := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hM.le)
      (by positivity : (0:ℝ) ≤ 6^r))
    exact_mod_cast hcnt.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd))
  have hh := log_le_log (mul_pos hS hB) hi
  rw [log_mul hS.ne' hB.ne',log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hM.ne',log_mul hK'.ne' hA.ne'] at hh
  exact ⟨S,hs,by linarith only [hh]⟩

/-- The common output of a prefix, retaining which cost pays for its marks. -/
def Reduced (A T P : Finset G) (r q : ℕ) (w z E : ℝ) : Prop :=
  ∃ (S Q : Finset G) (d : ℕ), Covers A S Q ∧ ProperBox Q d 1 ∧ d + q ≤ r ∧
    Cost A S Q ≤ Cost A T P + w - 2*z + E ∧ z ≤ Cost A T P + E

/-- The first list requires only one fibre per translate and a bound on
the mass captured by these fibres. -/
def AxisMass (A T P : Finset G) (r q : ℕ) (w z δ : ℝ) : Prop :=
  ∃ (F : Frame G r) (I : Finset (Fin r)) (B : Finset G),
    P = F.box F.l ∧ I.card = q ∧
    log ((∏ i ∈ I, (2*F.l i+1) : ℕ) : ℝ) = w ∧
    B.Nonempty ∧ B ⊆ A ∧ F.Fibres I B T ∧
    log A.card - log B.card ≤ w - z + δ

/-- The second list needs a cluster in a bounded number of translates
of a smaller-rank box. The size comparison includes the projection loss. -/
def ClusterMass (A T P : Finset G) (r q : ℕ) (w z δ : ℝ) : Prop :=
  ∃ (B M Q : Finset G) (d : ℕ), B.Nonempty ∧ B ⊆ A ∧ Covers B M Q ∧
    ProperBox Q d 1 ∧ d + q ≤ r ∧ log Q.card ≤ log P.card + w + δ ∧
    log M.card + log A.card - log B.card ≤ log T.card - z + δ

variable {K w z δ R : ℝ}

/-- Savings from fixing axes. The drop in log size is exactly the log
product of the removed side lengths. -/
theorem axis_saving (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K)
    (hc : Covers A T P) (hmass : AxisMass A T P r q w z δ)
    (hδ : 0 ≤ δ) (hR : 3*δ + 2*(log K + r * log 6) ≤ R) :
    Reduced A T P r q w z R := by
  obtain ⟨F,I,B,rfl,rfl,hw,hb,hba,hfib,hB⟩ := hmass
  obtain ⟨M,hM,hmt⟩ := F.fibre_cover I hfib
  have hp := F.cut_proper I
  obtain ⟨S,hs,hs'⟩ := promote ha hk hK hb hba hM hp (Nat.sub_le r I.card)
  have hr : I.card ≤ r := by simpa using card_le_univ I
  have hmp := (card_pos_of_cover hb hM).1
  have hlog := log_le_log hmp (show (M.card:ℝ) ≤ T.card by exact_mod_cast hmt)
  have hqp := (card_pos_of_cover ha hs).2
  have hl : (0:ℝ) < ((∏ i ∈ I, (2*F.l i+1) : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun _ _ => Nat.succ_pos _)
  have he := log_mul hqp.ne' hl.ne'
  rw [← Nat.cast_mul, F.cut_card, hw] at he
  obtain ⟨h₀,_⟩ := cost_split ha hc
  obtain ⟨h₁,h₂⟩ := cost_split ha hs
  unfold densityCost at h₀ h₁ h₂
  have hnon := log_natCast_nonneg T.card
  have hk' := log_nonneg (by linarith : 1 ≤ K)
  have hr' : 0 ≤ (r:ℝ) * log 6 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  exact ⟨S,_,_,hs,hp,by omega,by linarith only [h₀,h₁,hB,hlog,hs',he,hR,hδ],
    by linarith only [h₀,h₂,hB,hlog,hs',he,hR,hδ,hnon,hk',hr']⟩

/-- Savings from merging translates. Here it is the translate cost which
bounds the marked weight. -/
theorem relation_saving (ha : A.Nonempty) (hk : 2 ≤ K) (hK : doubling A ≤ K)
    (hc : Covers A T P) (hmass : ClusterMass A T P r q w z δ)
    (hδ : 0 ≤ δ) (hR : 3*δ + 2*(log K + r * log 6) ≤ R) :
    Reduced A T P r q w z R := by
  obtain ⟨B,M,Q,d,hb,hba,hM,hp,hd,hQ,hB⟩ := hmass
  obtain ⟨S,hs,hs'⟩ := promote ha hk hK hb hba hM hp (by omega : d ≤ r)
  obtain ⟨h₀,h₂⟩ := cost_split ha hc
  have h₁ := (cost_split ha hs).1
  unfold densityCost at h₀ h₁ h₂
  have hk' := log_nonneg (by linarith : 1 ≤ K)
  have hr' : 0 ≤ (r:ℝ) * log 6 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  exact ⟨S,Q,d,hs,hp,hd,by linarith only [h₀,h₁,hB,hQ,hs',hR],
    by linarith only [h₀,h₂,hB,hs',hR,hδ,log_natCast_nonneg S.card,hk',hr']⟩

/-- A nondecreasing cost list and the marked indices in it. -/
structure OrderData where
  n : ℕ
  c : ℕ → ℝ
  z : ℕ → ℝ
  sorted : Monotone c
  pos : ∀ i, 0 ≤ c i
  binary : ∀ i, z i = 0 ∨ z i = 1

/-- The missing two window estimates at a particular box. Neither
a new cover of A nor a bound on total marked cost is an input. -/
def Windows (A T P : Finset G) (r e : ℕ) (K R : ℝ) : Prop :=
  ∃ (δ : ℝ) (a b : OrderData), 0 ≤ δ ∧ 3*δ + 2*(log K + r * log 6) ≤ R ∧
    (e:ℝ) ≤ part a.z a.n + part b.z b.n ∧
    (∀ q, 0 < q → q ≤ a.n → AxisMass A T P r q (part a.c q) (seen a.c a.z q) δ) ∧
    (∀ q, 0 < q → q ≤ b.n → ClusterMass A T P r q (part b.c q) (seen b.c b.z q) δ)

theorem savings_of_windows {j e : ℕ} {V D : ℝ} (ha : A.Nonempty)
    (hk : 2 ≤ K) (hK : doubling A ≤ K) (hc : Covers A T P)
    (he : r-j = e) (he' : 0 < e) (hd : (e:ℝ) ≤ D)
    (hv : Cost A T P ≤ V) (hw : Windows A T P r e K R) :
    Savings (fun e V => (e:ℝ) ≤ D ∧ State A j e V) R e V := by
  obtain ⟨δ,a,b,hδ,hR,hab,haxis,hrel⟩ := hw
  have hlist : ∃ f : OrderData, (e:ℝ) ≤ 2 * part f.z f.n ∧
      ∀ q, 0 < q → q ≤ f.n → Reduced A T P r q (part f.c q) (seen f.c f.z q) R := by
    rcases le_total (part a.z a.n) (part b.z b.n) with h | h
    · exact ⟨b,by linarith,fun q hq hn => relation_saving ha hk hK hc (hrel q hq hn) hδ hR⟩
    · exact ⟨a,by linarith,fun q hq hn => axis_saving ha hk hK hc (haxis q hq hn) hδ hR⟩
  obtain ⟨f,hm,red⟩ := hlist
  have hn : 0 < f.n := by
    by_contra! hz
    simp [part,Nat.eq_zero_of_le_zero hz] at hm
    omega
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := red _ hn le_rfl
  refine ⟨f.n,f.c,f.z,f.sorted,f.pos,?_,?_,hm,ht.trans (by linarith),?_⟩
  · intro i
    rcases f.binary i with h|h <;> simp [h]
  · intro i
    rcases f.binary i with h|h <;> simp [h]
  intro q hq hqn
  obtain ⟨S,Q,d,hS,hQ,hd',hcost,_⟩ := red q hq (le_min_iff.mp hqn).1
  have hq' := (le_min_iff.mp hqn).2
  refine ⟨d-j,Cost A S Q,⟨le_trans ?_ hd,S,Q,d,hS,hQ,rfl,le_rfl⟩,by omega,
    by linarith only [hv,hcost]⟩
  exact_mod_cast (show d-j ≤ e by omega)

end Bukh.Rank
