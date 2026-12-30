import Research.Rank
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! Passing from a cover of a nonempty part of a set to a cover of the whole set.
The translate counts are stated without division, including in rank zero. -/
namespace Bukh.Rank

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {A B T P : Finset G} {r : ℕ}

/-- Each parameter difference lies within one old radius of a corner. -/
private lemma corner_cover (hp : ProperBox P r 1) :
    ∃ T : Finset G, Covers (P - P) T P ∧ T.card ≤ 2 ^ r := by
  obtain ⟨H, _, l, φ, _, hP, _⟩ := hp
  let corner : (Fin r → Bool) → Grid r := fun s i =>
    if s i then (l i : ℤ) else -(l i : ℤ)
  refine ⟨univ.image (fun s => φ (corner s)), ?_, card_image_le.trans ?_⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := (hP a).mp ha
    obtain ⟨w, hw, u, hu, rfl⟩ := (hP b).mp hb
    let s : Fin r → Bool := fun i => decide (u i ≤ z i)
    refine ⟨φ (corner s), mem_image.mpr ⟨s, mem_univ _, rfl⟩,
      y - w + φ (z - u - corner s), (hP _).mpr
        ⟨y - w, H.sub_mem hy hw, z - u - corner s, ?_, rfl⟩, ?_⟩
    · intro i
      have := hz i
      have := hu i
      simp only [Pi.sub_apply, corner, s, decide_eq_true_eq]
      split <;> omega
    · rw [add_sub_add_comm, map_sub, map_sub, add_left_comm, add_sub_cancel]
  · simp

theorem box_sub_cover (hp : ProperBox P r 1) :
    ∃ T : Finset G, Covers (P - P) T P ∧ T.card ≤ 3 ^ r := by
  obtain ⟨T, hT, ht⟩ := corner_cover hp
  exact ⟨T, hT, ht.trans (Nat.pow_le_pow_left (by decide) _)⟩

theorem box_sub_card (hp : ProperBox P r 1) :
    (P - P).card ≤ 2 ^ r * P.card := by
  obtain ⟨T, hT, ht⟩ := corner_cover hp
  have h : P - P ⊆ T + P := by
    intro x hx
    obtain ⟨t, ht, p, hp, rfl⟩ := hT x hx
    exact add_mem_add ht hp
  exact (card_le_card h).trans (card_add_le.trans (Nat.mul_le_mul_right _ ht))

omit [DecidableEq G] in
private lemma box_origin_nonempty (hp : ProperBox P r 1) : P.Nonempty := by
  obtain ⟨H, _, l, φ, _, hP, _⟩ := hp
  exact ⟨0 + φ 0, (hP _).mpr ⟨0, H.zero_mem, 0, by simp, rfl⟩⟩

/-- Take a largest disjoint family of translates. A point outside its
difference cover would give another disjoint translate. -/
private lemma packing (A : Finset G) (hP : P.Nonempty) :
    ∃ F : Finset G, A ⊆ F + (P - P) ∧ F.card * P.card ≤ (A + P).card := by
  let C := A.powerset.filter fun F => (F + P).card = F.card * P.card
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨F, hF, hmax⟩ := C.exists_max_image card hC
  obtain ⟨hFA, hpack⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hFA
  refine ⟨F, ?_, hpack.ge.trans (card_le_card (add_subset_add_right hsub))⟩
  intro x hx
  by_contra h
  have hnot : x ∉ F := fun hF => h (mem_add.mpr ⟨x, hF, 0, hP.zero_mem_sub, add_zero _⟩)
  have hd : Disjoint ({x} + P) (F + P) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨y, hy, p, hp, rfl⟩ := mem_add.mp hz
    obtain rfl := mem_singleton.mp hy
    obtain ⟨f, hf, q, hq, heq⟩ := mem_add.mp hz'
    apply h
    exact mem_add.mpr ⟨f, hf, q - p, sub_mem_sub hq hp,
      by rw [← add_sub_assoc, heq, add_sub_cancel_right]⟩
  have hi : insert x F ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx, hsub⟩), ?_⟩
    rw [card_insert_of_notMem hnot, ← singleton_union, union_add,
      card_union_of_disjoint hd, card_singleton_add, hpack, add_mul, one_mul, add_comm]
  exact (card_lt_card (ssubset_insert hnot)).not_ge (hmax _ hi)

/-- Packing followed by covering the difference box. -/
theorem pack_cover (hp : ProperBox P r 1) :
    ∃ S : Finset G, Covers A S P ∧ S.card * P.card ≤ (A + P).card * 3 ^ r := by
  obtain ⟨F, hF, hpack⟩ := packing A (box_origin_nonempty hp)
  obtain ⟨T, hT, ht⟩ := box_sub_cover hp
  refine ⟨F + T, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, d, hd, rfl⟩ := mem_add.mp (hF hx)
    obtain ⟨t, ht, p, hp, rfl⟩ := hT d hd
    exact ⟨f + t, add_mem_add hf ht, p, hp, (add_assoc _ _ _).symm⟩
  · calc
      (F + T).card * P.card ≤ F.card * T.card * P.card :=
        Nat.mul_le_mul_right _ card_add_le
      _ = F.card * P.card * T.card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul hpack ht

/-- The finite-set covering observation used for both prefix estimates.
A cover of B by T + P supplies the bound on the difference set B - P. -/
theorem prefix_ruzsa (hb : B.Nonempty) (hba : B ⊆ A) (hc : Covers B T P)
    (hp : ProperBox P r 1) :
    ∃ S : Finset G, Covers A S P ∧ S.card * B.card ≤ (A + A).card * T.card * 6 ^ r := by
  have hsub : B - P ⊆ T + (P - P) := by
    intro x hx
    obtain ⟨b, hb, p, hp, rfl⟩ := mem_sub.mp hx
    obtain ⟨t, ht, q, hq, rfl⟩ := hc b hb
    rw [add_sub_assoc]
    exact add_mem_add ht (sub_mem_sub hq hp)
  have hdiff : (B - P).card ≤ T.card * (2 ^ r * P.card) :=
    (card_le_card hsub).trans (card_add_le.trans (Nat.mul_le_mul_left _ (box_sub_card hp)))
  have htri := ruzsa_triangle_inequality_add_sub_add P B A
  rw [add_comm P A] at htri
  obtain ⟨S, hS, hpack⟩ := pack_cover (A := A) hp
  obtain ⟨b, hb⟩ := hb
  obtain ⟨_, _, p, hp, _⟩ := hc b hb
  refine ⟨S, hS, Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ⟨p, hp⟩)⟩
  calc
    S.card * B.card * P.card = B.card * (S.card * P.card) := by ac_rfl
    _ ≤ B.card * ((A + P).card * 3 ^ r) := Nat.mul_le_mul_left _ hpack
    _ = B.card * (A + P).card * 3 ^ r := (mul_assoc _ _ _).symm
    _ ≤ (B - P).card * (B + A).card * 3 ^ r := Nat.mul_le_mul_right _ htri
    _ ≤ T.card * (2 ^ r * P.card) * (A + A).card * 3 ^ r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hdiff (card_le_card (add_subset_add_right hba)))
    _ = (A + A).card * T.card * 6 ^ r * P.card := by
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
      ac_rfl

end Bukh.Rank
