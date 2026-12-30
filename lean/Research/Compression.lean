import Research.WeightDefs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Integer line compression. Replacing every parallel fibre by an initial
interval preserves the number of points and contracts sums and projections.
The order of the compressions is an explicit list. -/

noncomputable section
namespace Bukh.Rank.Compression

open Finset Function
open scoped Pointwise

variable {d : ℕ} {i j : Fin d} {A B : Finset (Grid d)} {x : Grid d} {t : ℤ}

/-- All coordinate values present on the line through `x`. -/
def line (i : Fin d) (A : Finset (Grid d)) (x : Grid d) : Finset ℤ :=
  (A.image fun y => y i).filter fun u => update x i u ∈ A

@[simp] lemma mem_line : t ∈ line i A x ↔ update x i t ∈ A := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨update x i t, h, update_self _ _ _⟩

@[simp] lemma line_update : line i A (update x i t) = line i A x := by
  ext
  simp only [mem_line, update_idem]

/-- One simultaneous replacement in direction `i`. -/
def compress (i : Fin d) (A : Finset (Grid d)) : Finset (Grid d) :=
  A.biUnion fun x => (Ico (0 : ℤ) (line i A x).card).image (update x i)

lemma mem_compress : x ∈ compress i A ↔ 0 ≤ x i ∧ x i < (line i A x).card := by
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := mem_biUnion.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    rw [update_self, line_update]
    exact mem_Ico.mp hu
  · rintro ⟨h₀, hlt⟩
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (line i A x).card by omega)
    refine mem_biUnion.mpr ⟨update x i u, mem_line.mp hu, mem_image.mpr ⟨x i, ?_, ?_⟩⟩
    · rw [line_update]
      exact mem_Ico.mpr ⟨h₀, hlt⟩
    · rw [update_idem, update_eq_self]

theorem line_compress (i : Fin d) (A : Finset (Grid d)) (x : Grid d) :
    line i (compress i A) x = Ico (0 : ℤ) (line i A x).card := by
  ext
  simp only [mem_line, mem_compress, update_self, line_update, mem_Ico]

private lemma fiber_card (i : Fin d) (A : Finset (Grid d)) (x : Grid d) :
    (A.filter fun y => update y i (0 : ℤ) = x).card =
      if x i = 0 then (line i A x).card else 0 := by
  split
  next h =>
    refine card_bij (fun y _ => y i) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA, rfl⟩ := mem_filter.mp hy
      simpa only [mem_line, update_idem, update_eq_self] using hyA
    · intro y hy z hz he
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      change y i = z i at he
      calc
        y = update x i (y i) := by rw [← hy', update_idem, update_eq_self]
        _ = z := by rw [he, ← hz', update_idem, update_eq_self]
    · intro u hu
      refine ⟨update x i u, mem_filter.mpr ⟨mem_line.mp hu, ?_⟩, update_self _ _ _⟩
      rw [update_idem, ← h, update_eq_self]
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact h (by rw [← (mem_filter.mp hy).2, update_self])

@[simp] theorem card_compress (i : Fin d) (A : Finset (Grid d)) :
    (compress i A).card = A.card := by
  let f (x : Grid d) := update x i (0 : ℤ)
  let V := (compress i A ∪ A).image f
  have h₁ : Set.MapsTo f (↑(compress i A)) (↑V) :=
    fun _ hx => mem_image_of_mem _ (mem_union_left _ hx)
  have h₂ : Set.MapsTo f (↑A) (↑V) :=
    fun _ hx => mem_image_of_mem _ (mem_union_right _ hx)
  rw [card_eq_sum_card_fiberwise h₁, card_eq_sum_card_fiberwise h₂]
  refine sum_congr rfl ?_
  intro x _
  simp only [f, fiber_card, line_compress, Int.card_Ico, sub_zero, Int.toNat_natCast]

theorem compress_mono (i : Fin d) (h : A ⊆ B) : compress i A ⊆ compress i B := by
  intro x hx
  obtain ⟨h₀, hx⟩ := mem_compress.mp hx
  have hline : line i A x ⊆ line i B x := fun _ ht => mem_line.mpr (h (mem_line.mp ht))
  exact mem_compress.mpr ⟨h₀, hx.trans_le (Int.ofNat_le.mpr (card_le_card hline))⟩

/-- Distinct sums from two parallel integer fibres. -/
private lemma line_sums {S T : Finset ℤ} (hs : S.Nonempty) (ht : T.Nonempty) :
    S.card + T.card ≤ (S + T).card + 1 := by
  let a := S.max' hs
  let b := T.min' ht
  have ha : a ∈ S := max'_mem _ _
  have hb : b ∈ T := min'_mem _ _
  have hsub : S + {b} ∪ ({a} + T.erase b) ⊆ S + T :=
    union_subset (add_subset_add_left (singleton_subset_iff.mpr hb))
      (add_subset_add (singleton_subset_iff.mpr ha) (erase_subset _ _))
  have hd : Disjoint (S + {b}) ({a} + T.erase b) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨w, hw, t, ht, he⟩ := mem_add.mp hz'
    obtain ⟨hnt, ht⟩ := mem_erase.mp ht
    have hv' := mem_singleton.mp hv
    have hw' := mem_singleton.mp hw
    have : u ≤ a := le_max' _ _ hu
    have : b ≤ t := min'_le _ _ ht
    omega
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_singleton_add, card_add_singleton, card_erase_of_mem hb] at h
  omega

theorem compress_add_subset (i : Fin d) (A B : Finset (Grid d)) :
    compress i A + compress i B ⊆ compress i (A + B) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨hx₀, hx⟩ := mem_compress.mp hx
  obtain ⟨hy₀, hy⟩ := mem_compress.mp hy
  have hsub : line i A x + line i B y ⊆ line i (A + B) (x + y) := by
    intro t ht
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp ht
    have he : update (x + y) i (u + v) = update x i u + update y i v := by
      ext j
      by_cases h : j = i
      · simp [h]
      · simp [update_of_ne h]
    rw [mem_line, he]
    exact add_mem_add (mem_line.mp hu) (mem_line.mp hv)
  have h := line_sums (card_pos.mp (show 0 < (line i A x).card by omega))
    (card_pos.mp (show 0 < (line i B y).card by omega))
  have := card_le_card hsub
  rw [mem_compress, Pi.add_apply]
  omega

/-- Keep exactly the coordinates in `J`, setting the rest to zero. -/
def project (J : Finset (Fin d)) (x : Grid d) : Grid d :=
  fun i => if i ∈ J then x i else 0

theorem project_compress (i : Fin d) (J : Finset (Fin d)) (A : Finset (Grid d)) :
    ((compress i A).image (project J)).card ≤ (A.image (project J)).card := by
  by_cases hi : i ∈ J
  · suffices (compress i A).image (project J) ⊆ compress i (A.image (project J)) from
      (card_le_card this).trans_eq (card_compress _ _)
    apply image_subset_iff.mpr
    intro x hx
    have hsub : line i A x ⊆ line i (A.image (project J)) (project J x) := by
      intro t ht
      apply mem_line.mpr
      refine mem_image.mpr ⟨update x i t, mem_line.mp ht, ?_⟩
      ext j
      by_cases hj : j = i
      · simp [project, hj, hi]
      · simp [project, update_of_ne hj]
    obtain ⟨h₀, hx⟩ := mem_compress.mp hx
    rw [mem_compress, show project J x i = x i by simp [project, hi]]
    exact ⟨h₀, hx.trans_le (Int.ofNat_le.mpr (card_le_card hsub))⟩
  · apply card_le_card
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₀, hx⟩ := mem_compress.mp hx
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (line i A x).card by omega)
    refine mem_image.mpr ⟨update x i t, mem_line.mp ht, ?_⟩
    ext j
    by_cases hj : j = i
    · simp [project, hj, hi]
    · simp [project, update_of_ne hj]

def DownAt (i : Fin d) (A : Finset (Grid d)) : Prop :=
  ∀ x ∈ A, 0 ≤ x i ∧ ∀ t, 0 ≤ t → t ≤ x i → update x i t ∈ A

theorem downAt_compress (i : Fin d) (A : Finset (Grid d)) : DownAt i (compress i A) := by
  intro x hx
  obtain ⟨h₀, h⟩ := mem_compress.mp hx
  refine ⟨h₀, ?_⟩
  intro t ht ht'
  rw [mem_compress, update_self, line_update]
  exact ⟨ht, ht'.trans_lt h⟩

theorem DownAt.preserve (h : DownAt j A) (i : Fin d) : DownAt j (compress i A) := by
  by_cases hji : j = i
  · subst j
    exact downAt_compress i A
  intro x hx
  obtain ⟨hx₀, hx⟩ := mem_compress.mp hx
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (line i A x).card by omega)
  constructor
  · simpa only [update_of_ne hji] using (h _ (mem_line.mp hu)).1
  intro t ht ht'
  have hsub : line i A x ⊆ line i A (update x j t) := by
    intro v hv
    rw [mem_line, update_comm hji]
    exact (h _ (mem_line.mp hv)).2 t ht (by rw [update_of_ne hji]; exact ht')
  rw [mem_compress, update_of_ne (Ne.symm hji)]
  exact ⟨hx₀, hx.trans_le (Int.ofNat_le.mpr (card_le_card hsub))⟩

/-- Process the list from left to right. -/
def run (axes : List (Fin d)) (A : Finset (Grid d)) : Finset (Grid d) :=
  axes.foldl (fun S i => compress i S) A

@[simp] lemma run_nil (A : Finset (Grid d)) : run [] A = A := rfl

@[simp] lemma run_cons (i : Fin d) (axes : List (Fin d)) (A : Finset (Grid d)) :
    run (i :: axes) A = run axes (compress i A) := rfl

@[simp] theorem card_run (axes : List (Fin d)) (A : Finset (Grid d)) :
    (run axes A).card = A.card := by
  induction axes generalizing A with
  | nil => rfl
  | cons i tail ih => rw [run_cons, ih, card_compress]

theorem run_mono (axes : List (Fin d)) (h : A ⊆ B) : run axes A ⊆ run axes B := by
  induction axes generalizing A B with
  | nil => exact h
  | cons i tail ih => exact ih (compress_mono i h)

theorem run_add_subset (axes : List (Fin d)) (A B : Finset (Grid d)) :
    run axes A + run axes B ⊆ run axes (A + B) := by
  induction axes generalizing A B with
  | nil => exact Subset.rfl
  | cons i tail ih =>
    exact (ih (compress i A) (compress i B)).trans (run_mono tail (compress_add_subset i A B))

theorem run_add_card (axes : List (Fin d)) (A B : Finset (Grid d)) :
    (run axes A + run axes B).card ≤ (A + B).card :=
  (card_le_card (run_add_subset axes A B)).trans_eq (card_run axes (A + B))

theorem project_run (axes : List (Fin d)) (J : Finset (Fin d)) (A : Finset (Grid d)) :
    ((run axes A).image (project J)).card ≤ (A.image (project J)).card := by
  induction axes generalizing A with
  | nil => exact le_rfl
  | cons i tail ih => exact (ih _).trans (project_compress i J A)

theorem DownAt.run (axes : List (Fin d)) (h : j ∈ axes ∨ DownAt j A) :
    DownAt j (run axes A) := by
  induction axes generalizing A with
  | nil => exact h.resolve_left (by simp)
  | cons i tail ih =>
    rw [run_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (downAt_compress _ _)
      · exact Or.inl h
    · exact Or.inr (h.preserve i)

theorem down_of_downAt (h : ∀ i, DownAt i A) : IsDown A := by
  intro x hx
  refine ⟨fun i => (h i x hx).1, ?_⟩
  intro y hy hyx
  have hpart (J : Finset (Fin d)) : (fun i => if i ∈ J then y i else x i) ∈ A := by
    induction J using Finset.induction_on with
    | empty => simpa using hx
    | @insert i J hi ih =>
      have hu := (h i _ ih).2 (y i) (hy i) (by simp [hi, hyx i])
      convert hu using 1
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
  simpa using hpart univ

theorem down_run {axes : List (Fin d)} (h : ∀ i, i ∈ axes) (A : Finset (Grid d)) :
    IsDown (run axes A) :=
  down_of_downAt (fun i => DownAt.run axes (Or.inl (h i)))

/-- The zero pattern of a parameter point. -/
def zeros (x : Grid d) : Finset (Fin d) := univ.filter fun i => x i = 0

/-- In a downset, deleting axes in `I` is the same as setting them to zero. -/
theorem project_zero (h : IsDown A) (I : Finset (Fin d)) :
    A.image (project Iᶜ) = A.filter (fun x => I ⊆ zeros x) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨hn, hd⟩ := h z hz
    refine mem_filter.mpr ⟨hd _ ?_ ?_, ?_⟩
    · intro i
      simp only [project]
      split <;> simp [hn i]
    · intro i
      simp only [project]
      split <;> simp [hn i]
    · intro i hi
      simp [zeros, project, hi]
  · intro hx
    obtain ⟨hx, hz⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x, hx, ?_⟩
    ext i
    by_cases hi : i ∈ I
    · have he : x i = 0 := (mem_filter.mp (hz hi)).2
      simp [project, he]
    · simp [project, hi]

/-- Count zeros after all the compressions by projecting after only
the first block of compressions. -/
theorem zeros_le_project (first last : List (Fin d)) (hall : ∀ i, i ∈ first ++ last)
    (I : Finset (Fin d)) (A : Finset (Grid d)) :
    ((run (first ++ last) A).filter (fun x => I ⊆ zeros x)).card ≤
      ((run first A).image (project Iᶜ)).card := by
  rw [← project_zero (down_run hall A)]
  have he : run (first ++ last) A = run last (run first A) := by
    simp only [run, List.foldl_append]
  rw [he]
  exact project_run _ _ _

section patterns
variable {Ω : Type} (F : Finset Ω) (m : Ω → ℝ) (D : Ω → Finset (Grid d))

/-- Weighted count of all points vanishing on `I`. -/
def zeroMass (I : Finset (Fin d)) : ℝ :=
  ∑ w ∈ F, m w * ((D w).filter fun x => I ⊆ zeros x).card

private def atomMass (I : Finset (Fin d)) : ℝ :=
  ∑ w ∈ F, m w * ((D w).filter fun x => zeros x = I).card

private lemma patterns_sum (g : Finset (Fin d) → ℝ) :
    ∑ I, g I * atomMass F m D I = ∑ w ∈ F, m w * ∑ z ∈ D w, g (zeros z) := by
  simp only [atomMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  rw [← mul_sum, ← sum_fiberwise' (D w) zeros g, mul_sum]
  refine sum_congr rfl ?_
  intro I _
  rw [sum_const, nsmul_eq_mul]
  ring

private lemma patterns_total :
    ∑ I, atomMass F m D I = ∑ w ∈ F, m w * (D w).card := by
  simpa using patterns_sum F m D (fun _ => 1)

private lemma patterns_weight (hD : ∀ w ∈ F, IsDown (D w)) :
    ∑ I, (2 : ℝ) ^ (d - I.card) * atomMass F m D I = ∑ w ∈ F, m w * weight (D w) := by
  rw [patterns_sum F m D (fun I => (2 : ℝ) ^ (d - I.card))]
  refine sum_congr rfl ?_
  intro w hw
  rw [weight, Nat.cast_sum]
  congr 1
  refine sum_congr rfl ?_
  intro x hx
  have he : (univ.filter fun i => 0 < x i) = (zeros x)ᶜ := by
    ext i
    have := (hD w hw x hx).1 i
    simp [zeros]
    omega
  rw [he, card_compl, Fintype.card_fin]
  push_cast
  rfl

/-- Select a largest zero pattern of mass at least `δ`. There are `2 ^ d`
patterns, so at most `2 ^ d * δ` total mass can be lost to larger ones.
The finite weighted family can index cells of window positions, cosets
and fibre levels. -/
theorem select_pattern (hm : ∀ w ∈ F, 0 ≤ m w) (hD : ∀ w ∈ F, IsDown (D w))
    {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ∑ w ∈ F, m w * (D w).card) :
    ∃ I : Finset (Fin d), δ ≤ zeroMass F m D I ∧
      (2 : ℝ) ^ (d - I.card) * ((∑ w ∈ F, m w * (D w).card) - 2^d * δ) ≤
        ∑ w ∈ F, m w * weight (D w) := by
  let good := univ.filter fun I => δ ≤ zeroMass F m D I
  have hne : good.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa [zeroMass] using h
  obtain ⟨I, hI, hmax⟩ := good.exists_max_image card hne
  refine ⟨I, (mem_filter.mp hI).2, ?_⟩
  rw [← patterns_weight F m D hD, ← patterns_total F m D]
  have he : (2 : ℝ)^d * δ = ∑ _J : Finset (Fin d), δ := by
    simp [Fintype.card_finset]
  rw [he, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum ?_
  intro J _
  have ha : 0 ≤ atomMass F m D J :=
    sum_nonneg fun w hw => mul_nonneg (hm w hw) (Nat.cast_nonneg _)
  by_cases hj : δ ≤ zeroMass F m D J
  · have hc := hmax J (mem_filter.mpr ⟨mem_univ _, hj⟩)
    have hp : (2 : ℝ) ^ (d - I.card) ≤ 2 ^ (d - J.card) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hc d)
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ hδ) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hp ha)
  · have hle : atomMass F m D J ≤ zeroMass F m D J := by
      refine sum_le_sum ?_
      intro w hw
      apply mul_le_mul_of_nonneg_left _ (hm w hw)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, he.ge⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hle.trans (not_le.mp hj).le))).trans (mul_nonneg (by positivity) ha)

end patterns
end Bukh.Rank.Compression
