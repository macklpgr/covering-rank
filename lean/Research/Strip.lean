import Research.Active

/-! A large projection of a fibre of the window positions forces many
whole pieces into a common strip in the remaining coordinates. -/
noncomputable section
namespace Bukh.Rank.Moving.Layout
open Finset Real
open scoped Classical
variable {G P C : Type} [AddCommGroup G] [AddCommGroup P] {r m : ℕ}
    {ψ : P →+ G} {f : P →+ (Fin r → ℝ)} {g : C → G} {I : Finset (Fin r)}
    {L : Fin r → ℕ} {W : Fin r → ℝ} {U : Finset (C × (Fin r → ℤ))} {S : G → Finset P}
    {T : Finset G} {B : C × (Fin r → ℤ) → Finset P}
    (H : Layout ψ f g I m L W U S T B) {c : C} {E : Finset (Fin r → ℤ)}
include H

lemma projected (hE : ∀ x ∈ E, (c,x) ∈ U) (J : Finset (Fin r))
    (prj : (Fin r → ℤ) → (Fin r → ℤ))
    (hp : ∀ x y, (∀ i ∈ J, x i = y i) → prj x = prj y) {t : G} (ht : t ∈ T)
    (ha : ∀ x ∈ E, (active ψ g S B (c,x) t).Nonempty) :
    ((E.image prj).card : ℝ) ≤ ∏ i ∈ J, 2 * W i := by
  have hx (y) (hy : y ∈ E.image prj) :
      ∃ x l, x ∈ E ∧ prj x = y ∧ l ∈ active ψ g S B (c,x) t := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl⟩ := ha x hx
    exact ⟨x,l,hx,rfl,hl⟩
  choose! x l hx he hl using hx
  apply packing _ _ (fun y i => (x y i:ℝ) - f (l y) i) W (fun i _ => H.width_one i)
  · intro y hy z hz i _
    exact H.difference (hE _ (hx _ hy)) (hE _ (hx _ hz)) ht (hl _ hy) (hl _ hz) i
  intro y hy z hz h
  refine (he _ hy).symm.trans ((hp _ _ ?_).trans (he _ hz))
  exact fun i hi => (H.separate (hE _ (hx _ hy)) (hE _ (hx _ hz))
    (hl _ hy) (hl _ hz) i (h i hi)).1

theorem strip (he : E.Nonempty) (hE : ∀ x ∈ E, (c,x) ∈ U)
    (D J : Finset (Fin r)) (htail : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∉ D, x i = y i)
    (prj : (Fin r → ℤ) → (Fin r → ℤ)) (hp : ∀ x y, (∀ i ∈ J, x i = y i) → prj x = prj y) :
    ∃ (M : Finset G) (p₀ : P), M.Nonempty ∧ M ⊆ T ∧
      ((E.image prj).card : ℝ) ≤ M.card * ∏ i ∈ J, 2 * W i ∧
      ∀ t ∈ M, (S t).Nonempty ∧ ∀ a ∈ S t, ∃ p : P,
        t + ψ a = g c + ψ p ∧ ∀ i ∉ D, |f p i - f p₀ i| ≤ W i := by
  let Y t := E.filter fun x => (active ψ g S B (c,x) t).Nonempty
  let M := T.filter fun t => (Y t).Nonempty
  have hcov (x) (hx : x ∈ E) : ∃ t ∈ M, x ∈ Y t := by
    obtain ⟨p,hp'⟩ := H.nonempty _ (hE x hx)
    obtain ⟨t,ht,l,hl,_⟩ := H.cover (hE x hx) hp'
    have hy : x ∈ Y t := mem_filter.mpr ⟨hx,l,hl⟩
    exact ⟨t,mem_filter.mpr ⟨ht,x,hy⟩,hy⟩
  obtain ⟨x₀,hx₀⟩ := he
  obtain ⟨t₀,ht₀,_⟩ := hcov x₀ hx₀
  obtain ⟨p₀,hp₀⟩ := H.nonempty _ (hE x₀ hx₀)
  refine ⟨M,p₀,⟨t₀,ht₀⟩,filter_subset _ _,?_,?_⟩
  · have hsub : E.image prj ⊆ M.biUnion (fun t => (Y t).image prj) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨t,ht,hxt⟩ := hcov x hx
      exact mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ hxt⟩
    have h := (card_le_card hsub).trans card_biUnion_le
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun t ht => H.projected (fun x hx => hE x (mem_filter.mp hx).1)
      J prj hp (mem_filter.mp ht).1 (fun _ hx => (mem_filter.mp hx).2)
  intro t ht
  obtain ⟨ht',x,hx⟩ := mem_filter.mp ht
  obtain ⟨hx',l,hl⟩ := mem_filter.mp hx
  obtain ⟨hl',b,hb,hp'⟩ := mem_active.mp hl
  refine ⟨⟨b,hb⟩,fun a ha => ⟨l+a,?_,?_⟩⟩
  · change g c + ψ l = t at hl'
    rw [map_add,← add_assoc,hl']
  intro i hi
  have hf := H.fits _ (hE _ hx') _ hp' i
  have hf₀ := H.fits _ (hE _ hx₀) _ hp₀ i
  simp only [map_add,Pi.add_apply,htail x hx' x₀ hx₀ i hi] at hf ⊢
  simp only at hf₀
  exact abs_le.mpr ⟨by linarith only [hf.1,hf₀.2,H.diam t ht' b hb a ha i],
    by linarith only [hf.2,hf₀.1,H.diam t ht' a ha b hb i]⟩

lemma weighted {N : ℕ} (hb : (∏ i, 2 * (W i / L i)) ≤ (N:ℝ)) {t} (ht : t ∈ T) :
    (∑ u ∈ U, (∏ i, (L i:ℝ))⁻¹ * ((active ψ g S B u t).card:ℝ)) ≤ N := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (H.total_bound ht) (by positivity)).trans (le_trans ?_ hb)
  rw [← div_eq_inv_mul,← prod_div_distrib]
  exact le_of_eq (prod_congr rfl fun _ _ => mul_div_assoc _ _ _)

end Bukh.Rank.Moving.Layout
