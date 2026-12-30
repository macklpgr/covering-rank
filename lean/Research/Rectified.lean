import Research.Expansion
import Research.FromWindows

/-!
Rank reduction when there is a lift with small doubling. This includes
every subset of one translate of a 2-proper box. The projection is taken
before any compression, so the marked coordinates can all be fixed at once.
-/
noncomputable section
namespace Bukh.Rank
open Finset Real Compression
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {r : ℕ} {K ε : ℝ}

lemma rank_of_expansion (hε : 0 < ε) (hε' : ε ≤ 1) {d : ℕ}
    (he : (2:ℝ)^d * (1-ε/8) ≤ K) : d ≤ target K ε := by
  have h : 0 < 1-ε/8 := by linarith
  have hl : -ε/2 ≤ log (1-ε/8) := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at ht
    have hi : (1-ε/8)⁻¹ ≤ 1 + ε/2 := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith
    linarith
  have h2 : 1/2 ≤ log 2 := by
    have := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at this
    linarith
  have he' := log_le_log (by positivity) he
  rw [log_mul (by positivity) h.ne',log_pow] at he'
  apply Nat.le_floor
  rw [← sub_le_iff_le_add, kappa, le_div_iff₀ (by linarith : 0 < log 2)]
  nlinarith

private lemma rank_pattern {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (B : Finset (Grid r × H)) (hb : B.Nonempty) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : ((B+B).card:ℝ) ≤ K * B.card) :
    ∃ I : Finset (Fin r), r-I.card ≤ target K ε ∧
      ε * B.card / (8 * (2:ℝ)^r) ≤ projectedCount [] I B := by
  let δ := ε * B.card / (8 * (2:ℝ)^r)
  let axes := (univ : Finset (Fin r)).toList
  have ha : ∀ i, i ∈ axes := by simp [axes]
  have hδ : δ ≤ B.card := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    have hh : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨I,hI,hp⟩ := prefix_weight ({()} : Finset Unit) (fun _ => 1) (fun _ => B)
    ha (by simp) (show 0 ≤ δ by unfold δ; positivity) (by simpa using hδ)
  simp only [sum_singleton,one_mul] at hI
  refine ⟨I,rank_of_expansion hε hε' ?_,by simpa using hp [] axes rfl I Subset.rfl⟩
  have hw : expansionWeight axes B ≤ (B+B).card := by
    simpa using exact_weight ha B B
  have hh : (B.card:ℝ) - 2^r * δ = (1 - ε/8) * B.card := by
    unfold δ
    field_simp
  rw [hh, ← mul_assoc] at hI
  exact (le_of_mul_le_mul_right (hI.trans ((Nat.cast_le.mpr hw).trans hs))
    (by exact_mod_cast card_pos.mpr hb : 0 < (B.card:ℝ)))

namespace Frame
variable (F : Frame G r)

/-- The number of projected parameters in a union of N translated
rectangles is bounded by N times the size of a single cut box. -/
lemma projection_count [Fintype F.H] {B : Finset (Grid r × F.H)} {X : Finset (Grid r)}
    (hx : ∀ p ∈ B, ∃ t ∈ X, ∀ i, (p.1 i - t i).natAbs ≤ F.l i)
    (I : Finset (Fin r)) :
    projectedCount [] I B ≤ X.card * (F.box (F.cut I)).card := by
  classical
  let R := Fintype.piFinset fun i => Icc (-(F.cut I i:ℤ)) (F.cut I i:ℤ)
  have hR : R.card = ∏ i, (2*F.cut I i+1) := by
    rw [Fintype.card_piFinset]
    refine prod_congr rfl ?_
    intro i _
    rw [Int.card_Icc]
    omega
  have hproj (a : ℕ) : ((level B a).image (project Iᶜ)).card ≤ X.card * R.card := by
    have hs : (level B a).image (project Iᶜ) ⊆ X.image (project Iᶜ) + R := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨w,u⟩,hp,he⟩ := mem_image.mp (mem_filter.mp hz).1
      change w = z at he
      subst w
      obtain ⟨t,ht,h⟩ := hx _ hp
      refine mem_add.mpr ⟨_,mem_image_of_mem _ ht,
        project Iᶜ z - project Iᶜ t,Fintype.mem_piFinset.mpr ?_,add_sub_cancel _ _⟩
      intro i
      have hzi : (z i-t i).natAbs ≤ F.l i := h i
      by_cases hi : i ∈ I
      · simp [project,cut,hi]
      · simp [project,cut,hi]; omega
    exact (card_le_card hs).trans (card_add_le.trans (Nat.mul_le_mul_right _ card_image_le))
  have hH : Fintype.card F.H = F.hf.toFinset.card := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card F.H.carrier = _
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset F.hf.toFinset,F.hf.coe_toFinset]
  unfold projectedCount
  apply le_trans (sum_le_sum (s:=range (Fintype.card F.H)) (fun k _ => hproj k))
  rw [sum_const,card_range,smul_eq_mul,hR,hH,F.card_box (F.cut_le I)]
  exact le_of_eq (by ring)
end Frame

open scoped Classical

/-- With doubling retained on the lift, weighted expansion alone gives
the desired logarithmic rank. The X and T factors count rectangles on
the lift and translates in the original group respectively. -/
theorem rank_of_lift {A T : Finset G} (ha : A.Nonempty) (F : Frame G r)
    (hc : Covers A T (F.box F.l)) (B : Finset (Grid r × F.H)) (X : Finset (Grid r))
    (hcard : A.card ≤ B.card)
    (hx : ∀ p ∈ B, ∃ t ∈ X, ∀ i, (p.1 i - t i).natAbs ≤ F.l i)
    (hk : 2 ≤ K) (hs : ((B+B).card:ℝ) ≤ K * B.card)
    (hε : 0 < ε) (hε' : ε ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (S Q : Finset G) (d : ℕ), Covers A S Q ∧ ProperBox Q d m ∧
      d ≤ target K ε ∧ Q.card ≤ A.card ∧
      ε * A.card * S.card ≤ 24 * (6*(m:ℝ))^(target K ε) * 4^r *
        X.card * T.card * (F.box F.l).card := by
  let : Fintype F.H := F.hf.fintype
  have hb := card_pos.mp ((card_pos.mpr ha).trans_le hcard)
  obtain ⟨I,hd,hproj⟩ := rank_pattern B hb hε hε' hs
  let b := target K ε
  have hb' : 1 ≤ b := Nat.le_floor (by push_cast; linarith [kappa_one hk])
  obtain ⟨Q,d,hsub,hq,hd',hqa,hq'⟩ := shrink_box (F.cut_proper I) hd hb' hm (card_pos.mpr ha)
  obtain ⟨S,hs,hpack⟩ := pack_cover (A:=A) (box_proper hq hm)
  refine ⟨S,Q,d,hs,hq,hd',hqa,?_⟩
  have hp : ProperBox (F.box F.l) r 1 :=
    ⟨F.H,F.hf,F.l,F.φ,F.pos,fun _ => F.mem_box,by simpa using F.inj⟩
  have hsum : A + Q ⊆ T + (F.box F.l - F.box F.l) := by
    intro x hx'
    obtain ⟨a,ha',q,hq₀,rfl⟩ := mem_add.mp hx'
    obtain ⟨t,ht,p,hp',rfl⟩ := hc a ha'
    rw [add_assoc,← sub_neg_eq_add p q]
    exact add_mem_add ht (sub_mem_sub hp' (box_neg hp (F.mono (F.cut_le I) (hsub hq₀))))
  have hpack' : (S.card:ℝ) * Q.card ≤
      T.card * ((2:ℝ)^r * (F.box F.l).card) * 3^b := by
    exact_mod_cast hpack.trans (Nat.mul_le_mul ((card_le_card hsum).trans (card_add_le.trans
      (Nat.mul_le_mul_left _ (box_sub_card hp)))) (Nat.pow_le_pow_right (by decide) hd'))
  have hpos : (0:ℝ) < Q.card := by
    exact_mod_cast Nat.pos_of_mul_pos_left ((card_pos.mpr ha).trans_le (cover_card hs))
  have hX : (1:ℝ) ≤ X.card := by
    obtain ⟨p,hp'⟩ := id hb
    obtain ⟨t,ht,_⟩ := hx p hp'
    exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨t,ht⟩)
  let L : ℝ := 8 * 2^r * X.card
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hX
  have hmin : ε * A.card ≤ L * (↑(min A.card (F.box (F.cut I)).card):ℝ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (by linarith : 0 ≤ L)]
    refine le_min (mul_le_mul_of_nonneg_right (hε'.trans hL) (by positivity)) ?_
    have hv : ε * B.card / (8*(2:ℝ)^r) ≤ X.card * ((F.box (F.cut I)).card:ℝ) :=
      hproj.trans (by exact_mod_cast F.projection_count hx I)
    have h' := (div_le_iff₀ (by positivity : 0 < 8*(2:ℝ)^r)).mp hv
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hε.le).trans
      (h'.trans_eq (by unfold L; ring))
  have hsize : ε * A.card ≤ L * (3 * (2*(m:ℝ))^b * Q.card) :=
    hmin.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq') (by linarith))
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [mul_assoc (ε * _)]
  exact (mul_le_mul hsize hpack' (by positivity) (by unfold L; positivity)).trans_eq
    (by unfold L b; rw [show (4:ℝ) = 2*2 by norm_num, show (6:ℝ) = 2*3 by norm_num]
        simp only [mul_pow]; ring)

/-- In one translate of a 2-proper box, pair sums lift without collisions.
This finite-set conclusion needs no starting-cover theorem or window estimates. -/
theorem rank_in_one_box {A P : Finset G} (ha : A.Nonempty) {a : G}
    (hc : Covers A {a} P) (hp : ProperBox P r 2)
    (hk : 2 ≤ K) (hK : doubling A ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (S Q : Finset G) (d : ℕ), Covers A S Q ∧ ProperBox Q d m ∧
      d ≤ target K ε ∧ Q.card ≤ A.card ∧
      ε * A.card * S.card ≤ 24 * (6*(m:ℝ))^(target K ε) * 4^r * P.card := by
  obtain ⟨H,hf,l,φ,hl,hp,hi⟩ := hp
  let F : Frame G r := ⟨H,hf,φ,l,hl,fun y hy y' hy' z z' hz hz' =>
    hi _ hy _ hy' z z' (fun i => by have := hz i; omega) (fun i => by have := hz' i; omega)⟩
  have he : P = F.box F.l := Finset.ext fun x => (hp x).trans F.mem_box.symm
  let f : Grid r × F.H → G := fun p => p.2.val + φ p.1
  have repr (x : A) : ∃ p : Grid r × F.H, (∀ i, (p.1 i).natAbs ≤ l i) ∧
      x.val = a + f p := by
    obtain ⟨t,ht,b,hb,hx⟩ := hc _ x.property
    obtain rfl := mem_singleton.mp ht
    obtain ⟨y,hy,z,hz,rfl⟩ := (hp _).mp hb
    exact ⟨(z,⟨y,hy⟩),hz,hx⟩
  choose g hg hfg using repr
  let B := A.attach.image g
  have hcard : B.card = A.card := by
    rw [show B = A.attach.image g from rfl,card_image_of_injective,card_attach]
    intro x y e
    exact Subtype.ext ((hfg x).trans ((congrArg (fun p => a + f p) e).trans (hfg y).symm))
  have hsum (p : Grid r × F.H) (hp' : p ∈ B+B) :
      (∀ i, (p.1 i).natAbs ≤ 2*l i) ∧ (a+a)+f p ∈ A+A := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hp'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    refine ⟨fun i => (Int.natAbs_add_le _ _).trans ?_,?_⟩
    · rw [two_mul]
      exact Nat.add_le_add (hg x i) (hg y i)
    · have hxy := add_mem_add x.property y.property
      rw [hfg x,hfg y,add_add_add_comm] at hxy
      have hadd : f (g x + g y) = f (g x) + f (g y) := by
        simp only [f,Prod.fst_add,Prod.snd_add,AddSubgroup.coe_add,map_add]
        rw [add_add_add_comm]
      rwa [hadd]
  have hle : (B+B).card ≤ (A+A).card := by
    refine card_le_card_of_injOn (fun p => a+a+f p) (fun p h => (hsum p h).2) ?_
    intro p h q h' e
    obtain ⟨hy,hz⟩ := hi _ p.2.property _ q.2.property p.1 q.1
      (hsum p h).1 (hsum q h').1 (add_left_cancel e)
    exact Prod.ext hz (Subtype.ext hy)
  rw [doubling_eq,div_le_iff₀ (by exact_mod_cast card_pos.mpr ha : (0:ℝ) < A.card)] at hK
  have hs : ((B+B).card:ℝ) ≤ K * B.card := by
    rw [hcard]
    exact (Nat.cast_le.mpr hle).trans hK
  have hx : ∀ p ∈ B, ∃ t ∈ ({0} : Finset (Grid r)), ∀ i, (p.1 i-t i).natAbs ≤ F.l i := by
    intro p h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨0,mem_singleton_self _,fun i => by simpa using hg x i⟩
  rw [he] at hc ⊢
  simpa using rank_of_lift ha F hc B {0} hcard.ge hx hk hs hε hε' m hm

end Bukh.Rank
