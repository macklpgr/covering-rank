import Research.Flags
import Research.Savings

/-! Disjoint pieces of a cover. Their parameters live in the original box.
Only small pieces are discarded. In particular no additive compatibility
of the parameters belonging to different translates is asserted. -/

noncomputable section
namespace Bukh.Rank
open Finset Prefix
open scoped Classical

variable {G : Type} [AddCommGroup G] {r : ℕ} {A T : Finset G} {ε : ℝ}

structure Pieces (A T : Finset G) (F : Frame G r) (ε : ℝ)
    (S : G → Finset (Grid r × F.H)) : Prop where
  bound : ∀ t ∈ T, ∀ p ∈ S t, ∀ i, (p.1 i).natAbs ≤ F.l i
  subset : ∀ t ∈ T, (S t).image (fun p => t + Dual.psi F p) ⊆ A
  disjoint : ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
    Disjoint ((S t).image (fun p => t + Dual.psi F p))
      ((S u).image (fun p => u + Dual.psi F p))
  large : ∀ t ∈ T, (S t).Nonempty → ε * A.card / (32 * T.card) ≤ ((S t).card:ℝ)
  mass : (1-ε/32)*A.card ≤ ((T.biUnion fun t =>
    (S t).image (fun p => t + Dual.psi F p)).card:ℝ)

variable {F : Frame G r} {S : G → Finset (Grid r × F.H)}

/-- Properness ensures that a subset of the parameters of one piece
has the same size as its image in the ambient group. -/
lemma Pieces.card_image (hs : Pieces A T F ε S) {t : G} (ht : t ∈ T)
    {B : Finset (Grid r × F.H)} (hb : B ⊆ S t) :
    (B.image (fun p => t + Dual.psi F p)).card = B.card := by
  apply card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hy,hz⟩ := F.inj _ p.2.property _ q.2.property _ _
    (hs.bound t ht _ (hb hp)) (hs.bound t ht _ (hb hq)) (add_left_cancel he)
  exact Prod.ext hz (Subtype.ext hy)

/-- Select one translate per point, then discard the small parts of
that partition. The retained pieces are indexed by the original T,
with empty fibres at the discarded translates. -/
theorem exists_pieces (ha : A.Nonempty) (F : Frame G r) (hc : Covers A T (F.box F.l))
    (hε : 0 < ε) : ∃ S, Pieces A T F ε S := by
  have ht := (card_pos_of_cover ha hc).1
  have repr : ∀ x ∈ A, ∃ (t : G) (p : Grid r × F.H),
      t ∈ T ∧ (∀ i, (p.1 i).natAbs ≤ F.l i) ∧ x = t + Dual.psi F p := by
    intro x hx
    obtain ⟨t,h,y,hy,rfl⟩ := hc x hx
    obtain ⟨b,hb,z,hz,rfl⟩ := F.mem_box.mp hy
    exact ⟨t,(z,⟨b,hb⟩),h,hz,rfl⟩
  choose! c p hp using repr
  let D := fun t => A.filter fun x => c x = t
  let α : ℝ := ε * A.card / (32 * T.card)
  let S := fun t => if α ≤ ((D t).card:ℝ) then (D t).image p else ∅
  let Y := fun t => (S t).image (fun a => t + Dual.psi F a)
  have hmem (t : G) {a} (h : a ∈ S t) : ∃ x ∈ A, c x = t ∧ p x = a := by
    unfold S at h
    split at h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
    · simp at h
  have hsub (t : G) : Y t ⊆ D t := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨x,hx₀,rfl,rfl⟩ := hmem t ha
    rw [← (hp x hx₀).2.2]
    exact mem_filter.mpr ⟨hx₀,rfl⟩
  have hkeep (t : G) (h : α ≤ ((D t).card:ℝ)) : D t ⊆ Y t := by
    intro x hx
    obtain ⟨hx',hcx⟩ := mem_filter.mp hx
    subst t
    exact mem_image.mpr ⟨p x,by rw [show S (c x) = _ from if_pos h]; exact mem_image_of_mem _ hx,
      (hp x hx').2.2.symm⟩
  have hpair : (T : Set G).PairwiseDisjoint Y := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ hx hy =>
      htu ((mem_filter.mp (hsub t hx)).2.symm.trans (mem_filter.mp (hsub u hy)).2)
  refine ⟨S,?_,?_,?_,?_,?_⟩
  · intro t _ a ha
    obtain ⟨x,hx,_,rfl⟩ := hmem t ha
    exact (hp x hx).2.1
  · exact fun t _ => (hsub t).trans (filter_subset _ _)
  · exact fun _ ht _ hu htu => hpair ht hu htu
  · intro t _ h
    have h' : α ≤ ((D t).card:ℝ) := by
      by_contra hn
      simp [S,hn] at h
    exact h'.trans (Nat.cast_le.mpr ((card_le_card (hkeep t h')).trans card_image_le))
  · have hbound (t : G) (_ : t ∈ T) : ((D t).card:ℝ) ≤ (Y t).card + α := by
      by_cases h : α ≤ ((D t).card:ℝ)
      · exact (Nat.cast_le.mpr (card_le_card (hkeep t h))).trans
          (le_add_of_nonneg_right (by unfold α; positivity))
      · exact (le_of_not_ge h).trans (le_add_of_nonneg_left (by positivity))
    have hcard : A.card = ∑ t ∈ T, (D t).card :=
      card_eq_sum_card_fiberwise (f := c) (fun x hx => (hp x hx).1)
    have he : (T.card:ℝ) * α = ε/32 * A.card := by unfold α; field_simp
    have hh := sum_le_sum hbound
    rw [← Nat.cast_sum, ← hcard, sum_add_distrib, ← Nat.cast_sum, ← card_biUnion hpair,
      sum_const, nsmul_eq_mul, he] at hh
    change _ ≤ ((T.biUnion Y).card:ℝ)
    linarith only [hh]

private lemma part_initial {n q : ℕ} (hq : q ≤ n) (f : ℕ → ℝ) :
    part f q = ∑ i ∈ Dual.initial n q, f i.val := by
  unfold part
  refine sum_bij' (fun i hi => (⟨i,(mem_range.mp hi).trans_le hq⟩ : Fin n))
    (fun i _ => i.val) (fun i hi => Dual.mem_initial.mpr (mem_range.mp hi))
    (fun i hi => mem_range.mpr (Dual.mem_initial.mp hi)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- A finite monotone list with marked positions gives prefix data
for the iteration. The construction also works for an empty list. -/
theorem order_of_monotone {n : ℕ} (f : Fin n → ℝ) (J : Finset (Fin n))
    (hf : Monotone f) (h0 : ∀ i, 0 ≤ f i) :
    ∃ b : OrderData, b.n = n ∧ part b.z b.n = J.card ∧
      ∀ q ≤ n, part b.c q = ∑ i ∈ Dual.initial n q, f i ∧
        seen b.c b.z q = ∑ i ∈ J ∩ Dual.initial n q, f i := by
  let c (i : ℕ) := if h : i < n then f ⟨i,h⟩ else ∑ i, f i
  let z (i : ℕ) : ℝ := if h : i < n then if (⟨i,h⟩ : Fin n) ∈ J then 1 else 0 else 0
  have hc : Monotone c := by
    intro i j hij
    by_cases hj : j < n
    · rw [show c j = _ from dif_pos hj, show c i = _ from dif_pos (hij.trans_lt hj)]
      exact hf hij
    · rw [show c j = _ from dif_neg hj]
      unfold c
      split
      · exact single_le_sum (fun i _ => h0 i) (mem_univ _)
      · exact le_rfl
  have hp : ∀ i, 0 ≤ c i := by
    intro i
    unfold c
    split
    · exact h0 _
    · exact sum_nonneg fun i _ => h0 i
  have hz : ∀ i, z i = 0 ∨ z i = 1 := by
    intro i
    unfold z
    split_ifs <;> simp
  refine ⟨⟨n,c,z,hc,hp,hz⟩,rfl,?_,?_⟩
  · change part z n = _
    rw [part_initial le_rfl]
    have h : Dual.initial n n = univ := by ext i; simp
    rw [h]
    simp [z]
  · intro q hq
    change part c q = _ ∧ seen c z q = _
    rw [seen, part_initial hq, part_initial hq]
    have he : J ∩ Dual.initial n q = (Dual.initial n q).filter (fun i => i ∈ J) := by
      ext i
      simp [and_comm]
    rw [he,sum_filter]
    simp [c,z]

end Bukh.Rank
