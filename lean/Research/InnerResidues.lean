import Research.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A dyadic count for integer points. At each scale we extend an independent
family of residues modulo two and bound the number of branches by the size
of its span. No volume estimates are needed. -/

noncomputable section
namespace Bukh.Rank.Inner
open Finset Module

variable {d : ℕ}

def parity : Grid d →+ (Fin d → ZMod 2) :=
  AddMonoidHom.mk' (fun x i => (x i : ZMod 2)) (by intro x y; ext i; simp)

private lemma even_diff {x y : Grid d} (h : parity x = parity y) :
    ∃ z : Grid d, x - y = (2 : ℕ) • z := by
  have he : parity (x-y) = 0 := by rw [map_sub, h, sub_self]
  have hall (i : Fin d) : (2 : ℤ) ∣ (x-y) i := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x-y) i) 2).mp (congrFun he i)
  choose z hz using hall
  exact ⟨z, funext fun i => by simpa [Pi.smul_apply, nsmul_eq_mul] using hz i⟩

/-- Inside a parity class, translation and division by two preserve the
number of points while halving the differences. -/
private lemma fibre {X : Finset (Grid d)} {a : Fin d → ZMod 2} (ha : a ∈ X.image parity) :
    ∃ Y : Finset (Grid d), Y.card = (X.filter fun x => parity x = a).card ∧
      ∀ y ∈ Y, ∀ z ∈ Y, ∃ u ∈ X, ∃ v ∈ X, (2 : ℕ) • (y-z) = u-v := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  let F := X.filter fun x => parity x = parity p
  have hs (x : F) : ∃ z : Grid d, (x : Grid d) - p = (2 : ℕ) • z :=
    even_diff (mem_filter.mp x.property).2
  choose f hf using hs
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    exact sub_left_inj (a := p) |>.mp (by rw [hf x, hf y, e])
  refine ⟨F.attach.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_attach]
  · intro y hy z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    refine ⟨x, (mem_filter.mp x.property).1, w, (mem_filter.mp w.property).1, ?_⟩
    rw [smul_sub, ← hf, ← hf, sub_sub_sub_cancel_right]

private lemma split_count {X : Finset (Grid d)} {M N : ℕ} (hc : (X.image parity).card ≤ M)
    (h : ∀ Y : Finset (Grid d),
      (∀ y ∈ Y, ∀ z ∈ Y, ∃ u ∈ X, ∃ v ∈ X, (2 : ℕ) • (y-z) = u-v) → Y.card ≤ N) :
    X.card ≤ M * N := by
  have hm : Set.MapsTo (⇑(parity (d := d))) X (X.image parity) := by
    intro x hx
    exact mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hm]
  refine le_trans (b := ∑ _a ∈ X.image parity, N) (sum_le_sum ?_) ?_
  · intro a ha
    obtain ⟨Y, he, hy⟩ := fibre ha
    rw [← he]
    exact h Y hy
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc

private lemma parity_count (X : Finset (Grid d)) : (X.image parity).card ≤ 2^d := by
  simpa [Fintype.card_fun, ZMod.card] using card_le_univ (X.image parity)

/-- Two initial parity splits handle the diameter of a doubled set. -/
lemma count_four {X : Finset (Grid d)} {N : ℕ}
    (h : ∀ Y : Finset (Grid d),
      (∀ y ∈ Y, ∀ z ∈ Y, ∃ u ∈ X, ∃ v ∈ X, (4 : ℕ) • (y-z) = u-v) → Y.card ≤ N) :
    X.card ≤ 4^d * N := by
  rw [show (4 : ℕ) = 2*2 by decide, mul_pow, mul_assoc]
  apply split_count (parity_count X)
  intro Y hY
  apply split_count (parity_count Y)
  intro Z hZ
  apply h
  intro z hz w hw
  obtain ⟨y, hy, y', hy', he⟩ := hZ z hz w hw
  obtain ⟨u, hu, v, hv, he'⟩ := hY y hy y' hy'
  exact ⟨u, hu, v, hv, by rw [show (4 : ℕ) = 2*2 by decide, mul_smul, he, he']⟩

private lemma span_count {X S : Finset (Grid d)}
    (h : ∀ x ∈ X, ∀ y ∈ X, parity (x-y) ∈
      Submodule.span (ZMod 2) (parity '' (S : Set (Grid d)))) :
    (X.image parity).card ≤ 2^S.card := by
  classical
  rcases X.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  let T := S.image parity
  let V := Submodule.span (ZMod 2) (T : Set (Fin d → ZMod 2))
  have hr : finrank (ZMod 2) V ≤ S.card := by
    have hs : finrank (ZMod 2) V ≤ T.card := by
      simpa [V] using finrank_span_le_card (R := ZMod 2) (T : Set (Fin d → ZMod 2))
    exact hs.trans card_image_le
  let f : V → (Fin d → ZMod 2) := fun v => (v : Fin d → ZMod 2) + parity w
  have hsub : X.image parity ⊆ univ.image f := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have hmem : parity (z-w) ∈ V := by simpa [V, T] using h z hz w hw
    exact mem_image.mpr ⟨⟨_, hmem⟩, mem_univ _, by simp [f, map_sub]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  exact Nat.pow_le_pow_right (by decide) hr

private lemma extend {B S : Finset (Grid d)} (hs : S ⊆ B)
    (hli : LinearIndepOn (ZMod 2) parity (S : Set (Grid d))) :
    ∃ T : Finset (Grid d), S ⊆ T ∧ T ⊆ B ∧ LinearIndepOn (ZMod 2) parity (T : Set (Grid d)) ∧
    ∀ x ∈ B, parity x ∈ Submodule.span (ZMod 2) (parity '' (T : Set (Grid d))) := by
  have h := coe_subset.mpr hs
  let ft := B.finite_toSet.subset (hli.extend_subset h)
  refine ⟨ft.toFinset, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => ft.mem_toFinset.mpr (hli.subset_extend h hx)
  · exact fun x hx => hli.extend_subset h (ft.mem_toFinset.mp hx)
  · rw [Set.Finite.coe_toFinset]
    exact hli.linearIndepOn_extend h
  · rw [Set.Finite.coe_toFinset]
    exact fun x hx => hli.image_subset_span_image_extend h ⟨x, hx, rfl⟩

private lemma halves_strict {B : Finset (Grid d)} (hb : ¬ ∀ x ∈ B, x = 0) :
    (B.filter fun x => (2:ℕ) • x ∈ B) ⊂ B := by
  push Not at hb
  obtain ⟨x, hx, hn⟩ := hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  obtain ⟨w, hw, hwmax⟩ := B.exists_max_image (fun z => (z i).natAbs) ⟨x,hx⟩
  apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
  refine ⟨w, hw, fun hh => ?_⟩
  have ht := hwmax _ (mem_filter.mp hh).2
  have hp := hwmax x hx
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by decide] at ht
  change x i ≠ 0 at hi
  omega

/-- The selected family is extended from the smallest dyadic dilates
outwards. Its lengths double each time the scale is enlarged.
The product of the resulting lengths controls every set whose differences
lie in the body. -/
theorem dyadic_axes (B : Finset (Grid d)) (half : ∀ x, (2:ℕ) • x ∈ B → x ∈ B) :
    ∃ (S : Finset (Grid d)) (a : Grid d → ℕ), S ⊆ B ∧
      LinearIndepOn (ZMod 2) parity (S : Set (Grid d)) ∧
      (∀ x ∈ S, 0 < a x ∧ (a x) • x ∈ B) ∧
      ∀ X : Finset (Grid d), (∀ x ∈ X, ∀ y ∈ X, x-y ∈ B) →
        X.card ≤ ∏ x ∈ S, 2 * a x := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hb : ∀ x ∈ B, x = 0
    · refine ⟨∅, fun _ => 1, empty_subset _, ?_, by simp, ?_⟩
      · rw [coe_empty]; exact linearIndepOn_empty _ _
      · intro X hX
        rw [prod_empty, card_le_one]
        exact fun x hx y hy => sub_eq_zero.mp (hb _ (hX x hx y hy))
    let C := B.filter fun x => (2:ℕ) • x ∈ B
    have hc : ∀ x, (2:ℕ) • x ∈ C → x ∈ C := by
      intro x hx
      have h := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨half x h, h⟩
    obtain ⟨S,a,hs,hi,ha,hvol⟩ := ih C (halves_strict hb) hc
    obtain ⟨T, hst, ht, hli, hspan⟩ := extend (hs.trans (filter_subset _ _)) hi
    let b := fun x => if x ∈ S then 2 * a x else 1
    refine ⟨T, b, ht, hli, ?_, ?_⟩
    · intro x hx
      by_cases h : x ∈ S
      · simp only [b, if_pos h, mul_smul]
        exact ⟨Nat.mul_pos (by decide) (ha x h).1, (mem_filter.mp (ha x h).2).2⟩
      · simpa [b, h] using ht hx
    · intro X hX
      have he : (∏ x ∈ T, 2 * b x) = 2^T.card * ∏ x ∈ S, 2 * a x := by
        unfold b
        rw [prod_mul_distrib, prod_const, prod_ite_mem, inter_eq_right.mpr hst]
      rw [he]
      apply split_count (span_count (fun x hx y hy => hspan _ (hX x hx y hy)))
      intro Y hY
      apply hvol
      intro y hy z hz
      obtain ⟨u,hu,v,hv,e⟩ := hY y hy z hz
      have h : (2:ℕ) • (y-z) ∈ B := e.symm ▸ hX u hu v hv
      exact mem_filter.mpr ⟨half _ h, h⟩

/-- Recover integer independence by successively halving any proposed
relation. Each coefficient is even by independence of the residues. -/
theorem lift_independent {ι : Type} [Fintype ι] {v : ι → Grid d}
    (h : LinearIndependent (ZMod 2) (parity ∘ v)) : LinearIndependent ℤ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  induction hn : (c i).natAbs using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_contra hi
    have he : ∑ j, ((c j : ℤ) : ZMod 2) • (parity ∘ v) j = 0 := by
      simp only [Function.comp_apply, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum, hc,
        map_zero]
    have hd (j : ι) : (2 : ℤ) ∣ c j := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) 2).mp
        (Fintype.linearIndependent_iff.mp h _ he j)
    choose a ha using hd
    have he' : (2:ℤ) • (∑ j, a j • v j) = 0 := by
      rw [Finset.smul_sum]
      simpa only [← mul_smul, ← ha] using hc
    have hz : ∑ j, a j • v j = 0 := by
      ext j
      have hh := congrFun he' j
      simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hlt : (a i).natAbs < n := by
      rw [ha, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by decide] at hn
      rw [ha] at hi
      omega
    have hai := ih _ hlt a hz rfl
    exact hi (by rw [ha, hai, mul_zero])

end Bukh.Rank.Inner
