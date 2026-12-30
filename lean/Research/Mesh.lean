import Research.Angular
import Mathlib.Data.Int.ModEq

/-!
Integer windows on an equal mesh. A circle has period 2m and a real
coordinate has no period. An interval of L consecutive positions has
exactly L residues if L is at most the period. The output interval
allows both a carry of a unit cell and the rounding of the translation
between coset representatives.
-/
noncomputable section
namespace Bukh.Rank.Mesh

open Finset Angular
open scoped Classical Pointwise

variable {r m : ℕ} {I : Finset (Fin r)} {L : Fin r → ℕ}
  {P G : Type} [AddCommGroup P] [AddCommGroup G] {ρ : P →+ G}
  {f : P →+ (Fin r → ℝ)}

/-- The integer offsets used to index positions, including the zero offset. -/
def digits (L : Fin r → ℕ) : Finset (Grid r) :=
  Fintype.piFinset fun i => Ico 0 (L i : ℤ)

lemma mem_digits {x : Grid r} : x ∈ digits L ↔ ∀ i, 0 ≤ x i ∧ x i < (L i : ℤ) := by
  simp only [digits, Fintype.mem_piFinset, mem_Ico]

lemma card_digits (L : Fin r → ℕ) : (digits L).card = ∏ i, L i := by
  simp [digits, Fintype.card_piFinset, Int.card_Ico]

/-- All positions for a single anchor, reducing the circle coordinates. -/
def slots (I : Finset (Fin r)) (m : ℕ) (L : Fin r → ℕ) (x : Grid r) :=
  (digits L).image fun k => wrap I m (x-k)

lemma slots_period (hm : 0 < m) (x : Grid r) : InPeriod I m (slots I m L x) := by
  intro y hy i hi
  obtain ⟨k, _, rfl⟩ := mem_image.mp hy
  have h : 0 < 2*(m:ℤ) := by omega
  simp only [wrap, if_pos hi, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩

lemma slots_card (hper : ∀ i ∈ I, L i ≤ 2*m) (x : Grid r) :
    (slots I m L x).card = ∏ i, L i := by
  unfold slots
  rw [card_image_iff.mpr, card_digits]
  intro a ha b hb he
  ext i
  have hx := congrFun he i
  by_cases hi : i ∈ I
  · simp only [wrap, if_pos hi, Pi.sub_apply] at hx
    have h : a i ≡ b i [ZMOD 2*(m:ℤ)] := by
      have h' : x i - a i ≡ x i - b i [ZMOD 2*(m:ℤ)] := hx
      simpa only [sub_sub_cancel] using h'.sub_left (x i)
    have hp := hper i hi
    have ha' := mem_digits.mp ha i
    have hb' := mem_digits.mp hb i
    rw [Int.ModEq, Int.emod_eq_of_lt ha'.1 (by omega), Int.emod_eq_of_lt hb'.1 (by omega)] at h
    exact h
  · simpa [wrap, hi] using hx

def anchor (x : Fin r → ℝ) : Grid r := fun i => ⌊x i⌋

def Inside (L : Fin r → ℕ) (y : Grid r) (v : Fin r → ℝ) : Prop :=
  ∀ i, (y i : ℝ) ≤ v i ∧ v i < y i + (L i : ℝ)

/-- Every position counted for an element contains one of its lifts.
The correction is made simultaneously in all circle coordinates. -/
lemma slot_lift
    (hsur : ∀ k : Grid r, ∃ p ∈ ρ.ker, ∀ i, f p i =
      if i ∈ I then 2*(m:ℝ)*(k i:ℝ) else 0)
    (p : P) {y : Grid r} (hy : y ∈ slots I m L (anchor (f p))) :
    ∃ q : P, ρ q = ρ p ∧ Inside L y (f q) := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
  let x := anchor (f p) - k
  let a : Grid r := fun i => x i / (2*(m:ℤ))
  obtain ⟨u, hu, he⟩ := hsur a
  refine ⟨p-u, by rw [map_sub, AddMonoidHom.mem_ker.mp hu, sub_zero], ?_⟩
  intro i
  have hw : (wrap I m x i : ℝ) = (x i : ℝ) - f u i := by
    rw [he]
    by_cases hi : i ∈ I
    · simp only [wrap, if_pos hi, Int.emod_def, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, a]
    · simp [wrap,hi]
  have hk' := mem_digits.mp hk i
  have h₀ : (0:ℝ) ≤ k i := by exact_mod_cast hk'.1
  have h₁ : (k i:ℝ) + 1 ≤ L i := by
    exact_mod_cast (show k i + 1 ≤ (L i:ℤ) by omega)
  change (wrap I m x i : ℝ) ≤ f (p-u) i ∧ f (p-u) i < (wrap I m x i : ℝ) + L i
  rw [hw, map_sub, Pi.sub_apply]
  have hx : (x i:ℝ) = (⌊f p i⌋:ℝ) - k i := Int.cast_sub _ _
  rw [hx]
  constructor
  · linarith only [Int.floor_le (f p i), h₀]
  · linarith only [Int.lt_floor_add_one (f p i), h₁]

/-- Output positions are indexed by the floor of the sum plus one.
They depend only on the element, even when it arises from many sums. -/
lemma shift_invariant
    (hint : ∀ p ∈ ρ.ker, ∀ i, ∃ a : ℤ, f p i =
      if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0)
    {p q : P} (h : ρ p = ρ q) (k : Grid r) :
    wrap I m (anchor (f p) + 1 - k) = wrap I m (anchor (f q) + 1 - k) := by
  have hu : p-q ∈ ρ.ker := by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
  ext i
  obtain ⟨a, ha⟩ := hint (p-q) hu i
  rw [map_sub, Pi.sub_apply] at ha
  by_cases hi : i ∈ I
  · rw [if_pos hi] at ha
    have he : f p i = f q i + (↑(2*(m:ℤ)*a):ℝ) := by
      push_cast
      linarith only [ha]
    simp only [wrap, if_pos hi, Pi.sub_apply, Pi.add_apply, anchor, he, Int.floor_add_intCast]
    rw [show ⌊f q i⌋ + 2*(m:ℤ)*a + (1:Grid r) i - k i =
      (⌊f q i⌋ + (1:Grid r) i - k i) + 2*(m:ℤ)*a by abel, Int.add_mul_emod_self_left]
  · rw [if_neg hi, sub_eq_zero] at ha
    simp only [wrap, if_neg hi, Pi.sub_apply, Pi.add_apply, anchor, ha]

/-- The two extra cells per coordinate cover both signs of the rounding
error. This loss is independent of the number of translates. -/
lemma sum_slots
    (hint : ∀ p ∈ ρ.ker, ∀ i, ∃ a : ℤ, f p i =
      if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0)
    {a b z : Grid r} {p q t u : P}
    (ha : Inside L a (f p)) (hb : Inside L b (f q)) (hz : z ∈ cube r 2)
    (he : ρ (p+q+t) = ρ u) :
    wrap I m (a+b+z+anchor (f t)) ∈
      slots I m (fun i => 2*L i+2) (anchor (f u)+1) := by
  let k := anchor (f (p+q+t)) + 1 - (a+b+z+anchor (f t))
  refine mem_image.mpr ⟨k, mem_digits.mpr ?_, ?_⟩
  · intro i
    have hz' := mem_cube.mp hz i
    have hl : a i + b i + ⌊f t i⌋ ≤ ⌊f (p+q+t) i⌋ := by
      rw [Int.le_floor, map_add, map_add, Pi.add_apply, Pi.add_apply]
      push_cast
      linarith only [(ha i).1, (hb i).1, Int.floor_le (f t i)]
    have hh : ⌊f (p+q+t) i⌋ ≤ a i + b i + ⌊f t i⌋ + 2*(L i:ℤ) := by
      rw [Int.floor_le_iff, map_add, map_add, Pi.add_apply, Pi.add_apply]
      push_cast
      linarith only [(ha i).2, (hb i).2, Int.lt_floor_add_one (f t i)]
    simp only [k, anchor, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  · rw [← shift_invariant hint he k, show anchor (f (p+q+t)) + 1 - k =
      a+b+z+anchor (f t) from sub_sub_cancel _ _]

end Bukh.Rank.Mesh
