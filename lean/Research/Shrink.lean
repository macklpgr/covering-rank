import Research.Rank
import Research.Subgroup

/-! Extract a large subbox below a size cutoff. Intermediate boxes may have
zero radii. Only the positive axes occur in the final parametrization. -/

noncomputable section
namespace Bukh.Rank
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {r : ℕ}

structure Frame (G : Type) [AddCommGroup G] (r : ℕ) where
  H : AddSubgroup G
  hf : H.carrier.Finite
  φ : Grid r →+ G
  l : Fin r → ℕ
  pos : ∀ i, 0 < l i
  inj : ∀ y ∈ H, ∀ y' ∈ H, ∀ z z' : Grid r, (∀ i, (z i).natAbs ≤ l i) →
    (∀ i, (z' i).natAbs ≤ l i) → y + φ z = y' + φ z' → y = y' ∧ z = z'

namespace Frame
variable (F : Frame G r)

def box (u : Fin r → ℕ) : Finset G :=
  (F.hf.toFinset ×ˢ Fintype.piFinset (fun i => Icc (-(u i : ℤ)) (u i : ℤ))).image
    (fun p => p.1 + F.φ p.2)

private lemma param {u : Fin r → ℕ} {p : G × Grid r} :
    p ∈ F.hf.toFinset ×ˢ Fintype.piFinset (fun i => Icc (-(u i : ℤ)) (u i : ℤ)) ↔
      p.1 ∈ F.H ∧ ∀ i, (p.2 i).natAbs ≤ u i := by
  simp only [mem_product, Set.Finite.mem_toFinset, Fintype.mem_piFinset, mem_Icc]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  omega

lemma mem_box {u : Fin r → ℕ} {a : G} :
    a ∈ F.box u ↔ ∃ y ∈ F.H, ∃ z : Grid r, (∀ i, (z i).natAbs ≤ u i) ∧ a = y + F.φ z := by
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact ⟨_, (F.param.mp hp).1, _, (F.param.mp hp).2, rfl⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact mem_image.mpr ⟨(y,z), F.param.mpr ⟨hy,hz⟩, rfl⟩

lemma mono {u v : Fin r → ℕ} (hu : u ≤ v) : F.box u ⊆ F.box v := by
  intro a ha
  obtain ⟨y,hy,z,hz,rfl⟩ := F.mem_box.mp ha
  exact F.mem_box.mpr ⟨y,hy,z,fun i => (hz i).trans (hu i),rfl⟩

lemma card_box {u : Fin r → ℕ} (hu : u ≤ F.l) :
    (F.box u).card = F.hf.toFinset.card * ∏ i, (2*u i+1) := by
  unfold box
  rw [card_image_of_injOn, card_product, Fintype.card_piFinset]
  · congr 1
    apply prod_congr rfl
    intro i _
    rw [Int.card_Icc]
    omega
  intro p hp q hq he
  obtain ⟨hy, hz⟩ := F.param.mp hp
  obtain ⟨hy', hz'⟩ := F.param.mp hq
  obtain ⟨h₁,h₂⟩ := F.inj _ hy _ hy' _ _ (fun i => (hz i).trans (hu i))
    (fun i => (hz' i).trans (hu i)) he
  exact Prod.ext h₁ h₂

/-- Delete all zero axes and inherit properness on the requested dilate. -/
lemma trimmed {u : Fin r → ℕ} {m : ℕ} (hu : ∀ i, m * u i ≤ F.l i) :
    ProperBox (F.box u) (Fintype.card {i // 0 < u i}) m := by
  let I := {i // 0 < u i}
  let d := Fintype.card I
  let e : I ≃ Fin d := Fintype.equivFin I
  let v := fun j => u (e.symm j).val
  let lift : Grid d →+ Grid r := AddMonoidHom.mk'
    (fun z i => if h : 0 < u i then z (e ⟨i,h⟩) else 0)
    (by intro x y; ext i; simp only [Pi.add_apply]; split <;> simp)
  have lift_val (z : Grid d) (i : Fin r) :
      lift z i = if h : 0 < u i then z (e ⟨i,h⟩) else 0 := rfl
  have coord (z : Grid d) (j : Fin d) : lift z (e.symm j).val = z j := by
    rw [lift_val, dif_pos (e.symm j).property]
    simp
  have bounds (k : ℕ) (z : Grid d) (hz : ∀ j, (z j).natAbs ≤ k * v j) (i : Fin r) :
      (lift z i).natAbs ≤ k * u i := by
    rw [lift_val]
    split
    · next h => simpa [v] using hz (e ⟨i,h⟩)
    · simp
  refine ⟨F.H,F.hf,v,F.φ.comp lift,fun j => (e.symm j).property,?_,?_⟩
  · intro a
    rw [F.mem_box]
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      let w : Grid d := fun j => z (e.symm j).val
      have hw : lift w = z := by
        ext i
        rw [lift_val]
        split
        · simp [w]
        · have := hz i
          omega
      exact ⟨y,hy,w,fun j => hz _,by rw [AddMonoidHom.comp_apply,hw]⟩
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact ⟨y,hy,lift z,by simpa using bounds 1 z (by simpa using hz),rfl⟩
  · intro y hy y' hy' z z' hz hz' he
    obtain ⟨ha,hb⟩ := F.inj _ hy _ hy' (lift z) (lift z')
      (fun i => (bounds m z hz i).trans (hu i))
      (fun i => (bounds m z' hz' i).trans (hu i)) he
    exact ⟨ha, funext fun j => (coord z j).symm.trans (by rw [hb,coord])⟩

end Frame

theorem frame_of_box {P : Finset G} (hp : ProperBox P r 1) :
    ∃ F : Frame G r, P = F.box F.l := by
  obtain ⟨H,hf,l,φ,hl,hp,hi⟩ := hp
  let F : Frame G r := ⟨H,hf,φ,l,hl,by simpa using hi⟩
  exact ⟨F, Finset.ext fun a => (hp a).trans F.mem_box.symm⟩

namespace Frame
variable (F : Frame G r)

/-- Grow the radii as far as possible under the cutoff. Increasing any one
radius by one multiplies the cardinality by at most three. -/
lemma cutoff {n : ℕ} (hn : F.hf.toFinset.card ≤ n) :
    ∃ u ≤ F.l, (F.box u).card ≤ n ∧ min n (F.box F.l).card ≤ 3 * (F.box u).card := by
  let p := fun k => ∃ u ≤ F.l, (F.box u).card = k
  have h0 : p F.hf.toFinset.card := by
    refine ⟨0,fun i => Nat.zero_le _,?_⟩
    rw [F.card_box (u:=0) (fun i => Nat.zero_le _)]
    simp
  obtain ⟨u,hu,he⟩ := Nat.findGreatest_spec hn h0
  refine ⟨u,hu,he.le.trans (Nat.findGreatest_le _),?_⟩
  by_cases h : u = F.l
  · rw [h]
    exact (min_le_right _ _).trans (by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hlt : u i < F.l i := lt_of_le_of_ne (hu i) hi
  let v := Function.update u i (u i + 1)
  have hv : v ≤ F.l := by
    intro j
    by_cases hji : j = i
    · simpa [v,hji] using hlt
    · simpa [v,hji] using hu j
  let b := fun j => 2*u j+1
  let Z := F.hf.toFinset.card * ∏ j ∈ univ.erase i, b j
  have hz : 0 < Z := Nat.mul_pos
    (card_pos.mpr ⟨0,F.hf.mem_toFinset.mpr F.H.zero_mem⟩) (prod_pos fun j _ => Nat.succ_pos _)
  have cu : (F.box u).card = Z * b i := by
    rw [F.card_box hu, ← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
  have cv : (F.box v).card = Z * (b i + 2) := by
    rw [F.card_box hv, ← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
    congr 1
    · congr 1
      exact prod_congr rfl fun j hj => by simp [v,b,(mem_erase.mp hj).1]
    · simp [v,b]; omega
  have hmore : (F.box u).card < (F.box v).card := by
    rw [cu,cv]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hz
  have hn' : n < (F.box v).card := lt_of_not_ge fun hle =>
    Nat.findGreatest_is_greatest (he.symm.trans_lt hmore) hle ⟨v,hv,rfl⟩
  apply (min_le_left _ _).trans (hn'.le.trans _)
  rw [cu,cv,mul_left_comm 3]
  exact Nat.mul_le_mul_left _ (by unfold b; omega)

lemma divide {m : ℕ} (hm : 1 ≤ m) {u : Fin r → ℕ} (hu : u ≤ F.l) :
    (F.box u).card ≤ (2*m)^r * (F.box (fun i => u i / m)).card := by
  have hv : (fun i => u i / m) ≤ F.l := fun i => (Nat.div_le_self _ _).trans (hu i)
  rw [F.card_box hu,F.card_box hv,mul_left_comm]
  apply Nat.mul_le_mul_left
  have h (i : Fin r) : 2*u i+1 ≤ 2*m*(2*(u i/m)+1) := by
    nlinarith only [Nat.lt_mul_div_succ (u i) hm, Nat.zero_le (m * (u i/m))]
  have := prod_le_prod' (s:=univ) fun i _ => h i
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin, mul_pow] using this

end Frame

/-- A subbox of a prescribed size up to a controlled factor. The lower
bound on the allowed rank is necessary when the original subgroup is large. -/
theorem shrink_box {P : Finset G} {b m n : ℕ} (hp : ProperBox P r 1)
    (hr : r ≤ b) (hb : 1 ≤ b) (hm : 1 ≤ m) (hn : 0 < n) :
    ∃ (Q : Finset G) (d : ℕ), Q ⊆ P ∧ ProperBox Q d m ∧ d ≤ b ∧ Q.card ≤ n ∧
      min n P.card ≤ 3 * (2*m)^b * Q.card := by
  obtain ⟨F,rfl⟩ := frame_of_box hp
  by_cases h : F.hf.toFinset.card ≤ n
  · obtain ⟨u,hu,hu',hlo⟩ := F.cutoff h
    let v := fun i => u i / m
    have hv : v ≤ u := fun i => Nat.div_le_self _ _
    have hd : Fintype.card {i // 0 < v i} ≤ r := by
      simpa using Fintype.card_subtype_le (fun i => 0 < v i)
    refine ⟨F.box v,_,F.mono (hv.trans hu),
      F.trimmed (fun i => (Nat.mul_div_le _ _).trans (hu i)),hd.trans hr,
      (card_le_card (F.mono hv)).trans hu',hlo.trans ?_⟩
    rw [mul_assoc 3]
    exact Nat.mul_le_mul_left _ ((F.divide hm hu).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by positivity) hr)))
  obtain ⟨Q,d,hq,hd,hs,hl,hH⟩ := subgroup_box F.H F.hf n m hn hm (not_le.mp h)
  refine ⟨Q,d,?_,hq,hd.trans hb,hs,(min_le_left _ _).trans (hl.trans ?_)⟩
  · intro x hx
    exact F.mem_box.mpr ⟨x,hH x hx,0,by simp,by simp⟩
  · apply Nat.mul_le_mul_right
    have hpow := Nat.pow_le_pow_right (show 0 < 2*m by positivity) hb
    rw [pow_one] at hpow
    omega

end Bukh.Rank
