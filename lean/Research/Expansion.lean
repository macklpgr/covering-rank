import Research.Compression
import Research.Weight

/-! Weighted expansion with a finite group factor. The levels are numbered
from zero: level k consists of those fibres with at least k+1 members. -/

noncomputable section
namespace Bukh.Rank

open Finset Compression
open scoped Pointwise

variable {d : ℕ} {H : Type} {B C : Finset (Grid d × H)} {k l : ℕ} {x : Grid d}

/-- Integer coordinates whose fibres over the finite group have size > k. -/
def level (B : Finset (Grid d × H)) (k : ℕ) : Finset (Grid d) :=
  (B.image Prod.fst).filter fun x => k < (B.filter fun p => p.1 = x).card

theorem mem_level :
    x ∈ level B k ↔ k < (B.filter fun p => p.1 = x).card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨p, hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  exact mem_image.mpr ⟨p, mem_filter.mp hp⟩

theorem nested_levels (B : Finset (Grid d × H)) (h : k ≤ l) :
    level B l ⊆ level B k :=
  fun _ hx => mem_level.mpr (h.trans_lt (mem_level.mp hx))

theorem nested_compressions (axes : List (Fin d)) (B : Finset (Grid d × H)) (h : k ≤ l) :
    run axes (level B l) ⊆ run axes (level B k) :=
  run_mono axes (nested_levels B h)

section finite

variable [Fintype H]

theorem sum_card_level (B : Finset (Grid d × H)) :
    ∑ k ∈ range (Fintype.card H), (level B k).card = B.card := by
  let s := B.image Prod.fst
  have hmap : Set.MapsTo Prod.fst (B : Set (Grid d × H)) (s : Set (Grid d)) :=
    fun _ hp => mem_image_of_mem Prod.fst hp
  simp only [level, card_filter (fun x => _ < _)]
  rw [sum_comm, card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl ?_
  intro z _
  let U := B.filter fun p => p.1 = z
  have hu : U.card ≤ Fintype.card H := by
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  have hr : (range (Fintype.card H)).filter (fun k => k < U.card) = range U.card := by
    ext k
    rw [mem_filter, mem_range, mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hu, h⟩⟩
  rw [← card_filter, hr, card_range]

theorem sum_card_compressed (axes : List (Fin d)) (B : Finset (Grid d × H)) :
    ∑ k ∈ range (Fintype.card H), (run axes (level B k)).card = B.card := by
  simp only [card_run, sum_card_level]

/-- Sum of the weighted counts of all compressed levels. -/
def expansionWeight (axes : List (Fin d)) (B : Finset (Grid d × H)) : ℕ :=
  ∑ k ∈ range (Fintype.card H), weight (run axes (level B k))

/-- Size of the projection after the first block of compressions, with
the height over the finite group retained as a separate coordinate. -/
def projectedCount (first : List (Fin d)) (J : Finset (Fin d)) (B : Finset (Grid d × H)) : ℕ :=
  ∑ k ∈ range (Fintype.card H), ((run first (level B k)).image (project Jᶜ)).card

/-- First-list selection for a finite weighted family of windows. The same
set of marked axes works for every split of the compression order, and
any subset of the marks may be used for the projection. -/
theorem prefix_weight {Ω : Type} (F : Finset Ω) (m : Ω → ℝ)
    (B : Ω → Finset (Grid d × H)) {axes : List (Fin d)} (ha : ∀ i, i ∈ axes)
    (hm : ∀ w ∈ F, 0 ≤ m w) {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ∑ w ∈ F, m w * (B w).card) :
    ∃ I : Finset (Fin d),
      (2 : ℝ) ^ (d - I.card) * ((∑ w ∈ F, m w * (B w).card) - 2^d * δ) ≤
        ∑ w ∈ F, m w * expansionWeight axes (B w) ∧
      ∀ first last : List (Fin d), first ++ last = axes → ∀ J ⊆ I,
        δ ≤ ∑ w ∈ F, m w * projectedCount first J (B w) := by
  let U := F ×ˢ range (Fintype.card H)
  let μ (p : Ω × ℕ) := m p.1
  let D (p : Ω × ℕ) := run axes (level (B p.1) p.2)
  have hsum : ∑ p ∈ U, μ p * (D p).card = ∑ w ∈ F, m w * (B w).card := by
    rw [sum_product]
    refine sum_congr rfl ?_
    intro w _
    simp only [μ, D, ← mul_sum, ← Nat.cast_sum, sum_card_compressed]
  have hw : ∑ p ∈ U, μ p * weight (D p) =
      ∑ w ∈ F, m w * expansionWeight axes (B w) := by
    rw [sum_product]
    simp only [μ, D, expansionWeight, Nat.cast_sum, mul_sum]
  obtain ⟨I, hI, hc⟩ := select_pattern U μ D
    (fun p hp => hm _ (mem_product.mp hp).1) (fun _ _ => down_run ha _) hδ (h.trans_eq hsum.symm)
  rw [hsum, hw] at hc
  refine ⟨I, hc, ?_⟩
  intro first last he J hJ
  apply hI.trans
  rw [zeroMass, sum_product]
  refine sum_le_sum ?_
  intro w hF
  simp only [μ, D, projectedCount, Nat.cast_sum, mul_sum]
  refine sum_le_sum ?_
  intro k _
  apply mul_le_mul_of_nonneg_left _ (hm _ hF)
  apply Nat.cast_le.mpr
  rw [← he]
  refine le_trans ?_ (zeros_le_project first last (by rw [he]; exact ha) J _)
  apply card_le_card
  intro z hz
  obtain ⟨hz, hIz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, hJ.trans hIz⟩

end finite

variable [AddCommGroup H] [DecidableEq H]

/-- A whole fibre can be translated by any single element of the second fibre. -/
theorem level_add_subset (B C : Finset (Grid d × H)) (k : ℕ) :
    level B k + level C 0 ⊆ level (B + C) k := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨c, hc⟩ := card_pos.mp (mem_level.mp hy)
  obtain ⟨hcC, hcy⟩ := mem_filter.mp hc
  apply mem_level.mpr
  refine (mem_level.mp hx).trans_le (card_le_card_of_injOn (fun b => b + c) ?_ ?_)
  · intro b hb
    obtain ⟨hbB, hbx⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨add_mem_add hbB hcC, congrArg₂ (· + ·) hbx hcy⟩
  · intro a ha b hb he
    exact add_right_cancel he

private lemma weight_mono {P Q : Finset (Grid d)} (h : P ⊆ Q) :
    weight P ≤ weight Q :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

variable [Fintype H]

private theorem expansion_one_side
    {axes : List (Fin d)} (ha : ∀ i, i ∈ axes)
    (hw : weight (run axes (level B 0)) ≤ weight (run axes (level C 0))) :
    expansionWeight axes B ≤ (B + C).card := by
  rw [← sum_card_level (B + C)]
  apply sum_le_sum
  intro k _
  let P := run axes (level B k)
  let Q := run axes (level C 0)
  have hle : weight P ≤ weight Q :=
    (weight_mono (nested_compressions axes B (Nat.zero_le k))).trans hw
  have hsq : weight P ^ 2 ≤ (P + Q).card ^ 2 := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ hle).trans (weight_sumset (down_run ha _) (down_run ha _))
  have hw' : weight P ≤ (P + Q).card := by nlinarith
  exact hw'.trans ((run_add_card axes _ _).trans (card_le_card (level_add_subset B C k)))

/-- Weighted expansion for two finite subsets of an integer grid times
a finite abelian group. All axes must be processed in the same order. -/
theorem exact_weight
    {axes : List (Fin d)} (ha : ∀ i, i ∈ axes) (B C : Finset (Grid d × H)) :
    min (expansionWeight axes B) (expansionWeight axes C) ≤ (B + C).card := by
  rcases le_total (weight (run axes (level B 0))) (weight (run axes (level C 0))) with h | h
  · exact (min_le_left _ _).trans (expansion_one_side ha h)
  · rw [add_comm B C]
    exact (min_le_right _ _).trans (expansion_one_side ha h)

end Bukh.Rank
