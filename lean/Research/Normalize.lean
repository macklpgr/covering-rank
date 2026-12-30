import Research.Shrink
import Research.Ruzsa

/-! Turn an actual terminal cover into an m-proper cover of size at most |A|.
No hypothesis about the starting cover or about savings is used here. -/

noncomputable section
namespace Bukh.Rank
open Finset Real
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {A P T : Finset G} {r b m : ℕ}

lemma cover_card (hc : Covers A T P) : A.card ≤ T.card * P.card := by
  classical
  have h : A ⊆ T + P := by
    intro a ha
    obtain ⟨t,ht,x,hx,rfl⟩ := hc _ ha
    exact add_mem_add ht hx
  exact (card_le_card h).trans card_add_le

lemma box_proper (hp : ProperBox P r m) (hm : 1 ≤ m) : ProperBox P r 1 := by
  obtain ⟨H,hf,l,φ,hl,hmemb,hi⟩ := hp
  refine ⟨H,hf,l,φ,hl,hmemb,?_⟩
  intro y hy y' hy' z z' hz hz'
  exact hi y hy y' hy' z z' (fun i => (hz i).trans (Nat.mul_le_mul_right _ hm))
    (fun i => (hz' i).trans (Nat.mul_le_mul_right _ hm))

lemma box_neg (hp : ProperBox P r m) {x : G} (hx : x ∈ P) : -x ∈ P := by
  obtain ⟨H,_,l,φ,_,hP,_⟩ := hp
  obtain ⟨y,hy,z,hz,rfl⟩ := (hP _).mp hx
  exact (hP _).mpr ⟨-y,H.neg_mem hy,-z,by simpa using hz,by simp [add_comm]⟩

/-- Integer form of normalization. The two factors of |T| allow for
both the cost of covering P and the possibility that |P| is less than |A|. -/
theorem normalize_cover (ha : A.Nonempty) (hc : Covers A T P) (hp : ProperBox P r 1)
    (hr : r ≤ b) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    ∃ (S Q : Finset G) (d : ℕ), Covers A S Q ∧ ProperBox Q d m ∧
      d ≤ b ∧ Q.card ≤ A.card ∧ S.card * A.card ≤
        (3*m)^b * 12^b * (T.card * P.card * T.card) := by
  classical
  obtain ⟨Q,d,hsub,hq,hd,hsmall,hlo⟩ := shrink_box hp hr hb hm (card_pos.mpr ha)
  obtain ⟨S,hs,hpack⟩ := pack_cover (A:=A) (box_proper hq hm)
  have hA := cover_card hc
  have hpos := card_pos.mpr ha
  have ht : 1 ≤ T.card := Nat.pos_of_mul_pos_right (hpos.trans_le hA)
  have hqpos : 0 < Q.card := Nat.pos_of_mul_pos_left (hpos.trans_le (cover_card hs))
  have hsum : A + Q ⊆ T + (P - P) := by
    intro x hx
    obtain ⟨a,ha',q,hq',rfl⟩ := mem_add.mp hx
    obtain ⟨t,ht,p,hp',rfl⟩ := hc a ha'
    rw [add_assoc,← sub_neg_eq_add p q]
    exact add_mem_add ht (sub_mem_sub hp' (box_neg hp (hsub hq')))
  have hcount : S.card * Q.card ≤ T.card * (2^b * P.card) * 3^b :=
    hpack.trans (Nat.mul_le_mul ((card_le_card hsum).trans (card_add_le.trans
      (Nat.mul_le_mul_left _ ((box_sub_card hp).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hr)))))) (Nat.pow_le_pow_right (by decide) hd))
  have hsize : A.card ≤ T.card * (3 * (2*m)^b * Q.card) := by
    apply le_trans _ (Nat.mul_le_mul_left T.card hlo)
    rw [mul_min]
    exact le_min (Nat.le_mul_of_pos_left _ ht) hA
  refine ⟨S,Q,d,hs,hq,hd,hsmall,Nat.le_of_mul_le_mul_right ?_ hqpos⟩
  calc
    S.card * A.card * Q.card = S.card * Q.card * A.card := by ac_rfl
    _ ≤ T.card * (2^b * P.card) * 3^b * (T.card * (3 * (2*m)^b * Q.card)) :=
      Nat.mul_le_mul hcount hsize
    _ = 3 * (12*m)^b * (T.card * P.card * T.card) * Q.card := by
      rw [show 12*m = 2*3*(2*m) by ring]
      simp only [mul_pow]
      ring
    _ ≤ 3^b * (12*m)^b * (T.card * P.card * T.card) * Q.card := by
      have hh := Nat.pow_le_pow_right (show 0 < 3 by decide) hb
      rw [pow_one] at hh
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
    _ = _ := by rw [← mul_pow,← mul_pow]; ring

theorem normalize_state {j e : ℕ} {V : ℝ} (ha : A.Nonempty)
    (h : State A j e V) (hr : j + e ≤ b) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    Goal A b m (V + b * log 12) := by
  obtain ⟨T,P,r,hc,hp,he,hV⟩ := h
  obtain ⟨S,Q,d,hs,hq,hd,hsmall,hcount⟩ := normalize_cover ha hc hp (by omega : r ≤ b) hb hm
  refine ⟨S,Q,d,hs,hq,hd,hsmall,?_⟩
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hpos := (card_pos.mpr ha).trans_le (cover_card hc)
  have ht : 0 < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hpos
  have hp' : 0 < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hpos
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_left hV _))
    (by positivity : 0 ≤ (3*(m:ℝ))^b))
  rw [Cost,exp_add,exp_add,exp_log (by positivity),exp_log ht,← log_pow,
      exp_log (by positivity)]
  apply (mul_le_mul_iff_left₀ ha').mp
  calc
    _ ≤ (3*(m:ℝ))^b * 12^b * (T.card * (P.card:ℝ) * T.card) := by exact_mod_cast hcount
    _ = _ := by field_simp

end Bukh.Rank
