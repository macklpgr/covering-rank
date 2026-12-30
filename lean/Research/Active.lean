import Research.PackingGrid
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FieldSimp

/-! Count the active shifts by unfolding the windows in a common grid. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Real
open scoped Classical
variable {G P C : Type} [AddCommGroup G] [AddCommGroup P] {r m : ℕ}

structure Layout (ψ : P →+ G) (f : P →+ (Fin r → ℝ)) (g : C → G)
    (I : Finset (Fin r)) (m : ℕ) (L : Fin r → ℕ) (W : Fin r → ℝ)
    (U : Finset (C × (Fin r → ℤ))) (S : G → Finset P) (T : Finset G) (B : (C × (Fin r → ℤ)) → Finset P) : Prop where
  coset : ∀ c d p p', g c + ψ p = g d + ψ p' → c = d
  ker : ∀ p ∈ ψ.ker, ∀ i, ∃ a : ℤ, f p i = if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0
  faithful : ∀ p ∈ ψ.ker, f p = 0 → p = 0
  pos : ∀ i, 0 < L i
  small : ∀ i ∈ I, L i ≤ 2*m
  width : ∀ i, (L i:ℝ) ≤ W i
  period : ∀ u ∈ U, ∀ i ∈ I, 0 ≤ u.2 i ∧ u.2 i < (↑(2*m : ℕ):ℤ)
  fits : ∀ u ∈ U, ∀ p ∈ B u, ∀ i, (u.2 i:ℝ) ≤ f p i ∧ f p i < u.2 i + (L i:ℝ)
  diam : ∀ t ∈ T, ∀ a ∈ S t, ∀ b ∈ S t, ∀ i, f a i - f b i + L i ≤ W i
  assign : ∀ u ∈ U, ∀ p ∈ B u, ∃ t ∈ T, ∃ a ∈ S t, g u.1 + ψ p = t + ψ a
  nonempty : ∀ u ∈ U, (B u).Nonempty

def active (ψ : P →+ G) (g : C → G) (S : G → Finset P) (B : (C × (Fin r → ℤ)) → Finset P)
    (u : (C × (Fin r → ℤ))) (t : G) : Finset P :=
  ((B u ×ˢ S t).filter fun v => g u.1 + ψ v.1 = t + ψ v.2).image fun v => v.1 - v.2

variable {ψ : P →+ G} {f : P →+ (Fin r → ℝ)} {g : C → G} {I : Finset (Fin r)}
    {L : Fin r → ℕ} {W : Fin r → ℝ} {U : Finset (C × (Fin r → ℤ))} {S : G → Finset P}
    {T : Finset G} {B : (C × (Fin r → ℤ)) → Finset P} {t : G} {u v : (C × (Fin r → ℤ))} {l k : P}

lemma mem_active : l ∈ active ψ g S B u t ↔
    g u.1 + ψ l = t ∧ ∃ a ∈ S t, l + a ∈ B u := by
  constructor
  · intro h
    obtain ⟨⟨p,a⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨h',he⟩ := mem_filter.mp hh
    obtain ⟨hp,ha⟩ := mem_product.mp h'
    change g u.1 + ψ p = t + ψ a at he
    change g u.1 + ψ (p-a) = t ∧ ∃ b ∈ S t, p-a+b ∈ B u
    rw [map_sub,← add_sub_assoc,he,add_sub_cancel_right]
    exact ⟨rfl,a,ha,by simpa using hp⟩
  · rintro ⟨he,a,ha,hp⟩
    exact mem_image.mpr ⟨(l+a,a),mem_filter.mpr ⟨mem_product.mpr ⟨hp,ha⟩,by
      change g u.1 + ψ (l+a) = t + ψ a
      rw [map_add,← add_assoc,he]⟩,add_sub_cancel_right _ _⟩

namespace Layout
variable (H : Layout ψ f g I m L W U S T B)
include H

theorem cover (hu : u ∈ U) {p} (hp : p ∈ B u) :
    ∃ t ∈ T, ∃ l ∈ active ψ g S B u t, ∃ a ∈ S t, p = l + a := by
  obtain ⟨t,ht,a,ha,he⟩ := H.assign u hu p hp
  refine ⟨t,ht,p-a,mem_active.mpr ⟨?_,a,ha,by simpa⟩,a,ha,(sub_add_cancel _ _).symm⟩
  rw [map_sub,← add_sub_assoc,he,add_sub_cancel_right]

lemma difference (hu : u ∈ U) (hv : v ∈ U) (ht : t ∈ T)
    (hl : l ∈ active ψ g S B u t) (hk : k ∈ active ψ g S B v t) (i : Fin r) :
    ((u.2 i:ℝ) - f l i) - (v.2 i - f k i) ≤ W i := by
  obtain ⟨_,a,ha,hp⟩ := mem_active.mp hl
  obtain ⟨_,b,hb,hq⟩ := mem_active.mp hk
  have h := (H.fits u hu _ hp i).1
  have h' := (H.fits v hv _ hq i).2
  rw [map_add,Pi.add_apply] at h h'
  linarith only [h,h',H.diam t ht a ha b hb i]

lemma same (hl : l ∈ active ψ g S B u t) (hk : k ∈ active ψ g S B v t) :
    u.1 = v.1 ∧ l-k ∈ ψ.ker := by
  have h := (mem_active.mp hl).1.trans (mem_active.mp hk).1.symm
  have he := H.coset _ _ _ _ h
  rw [he] at h
  exact ⟨he,by rw [AddMonoidHom.mem_ker,map_sub,add_left_cancel h,sub_self]⟩

lemma separate (hu : u ∈ U) (hv : v ∈ U)
    (hl : l ∈ active ψ g S B u t) (hk : k ∈ active ψ g S B v t) (i : Fin r)
    (he : |((u.2 i:ℝ) - f l i) - (v.2 i - f k i)| < 1) :
    u.2 i = v.2 i ∧ f l i = f k i := by
  obtain ⟨a,ha⟩ := H.ker _ (H.same hl hk).2 i
  rw [map_sub,Pi.sub_apply] at ha
  by_cases hi : i ∈ I
  · rw [if_pos hi] at ha
    exact period_cancel (H.period u hu i hi) (H.period v hv i hi) ⟨a,ha⟩ he
  rw [if_neg hi] at ha
  have hh := sub_eq_zero.mp ha
  rw [hh,sub_sub_sub_cancel_right] at he
  refine ⟨?_,hh⟩
  by_contra hne
  exact he.not_ge (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne))

lemma width_one (i) : 1 ≤ W i :=
  le_trans (by exact_mod_cast H.pos i : (1:ℝ) ≤ L i) (H.width i)

lemma local_bound (hu : u ∈ U) (ht : t ∈ T) :
    ((active ψ g S B u t).card : ℝ) ≤ ∏ i, 2 * (W i / L i) := by
  have hp (i) : 0 < (L i : ℝ) := by exact_mod_cast H.pos i
  apply packing _ _ (fun l i => ((u.2 i:ℝ) - f l i) / L i)
  · exact fun i _ => (one_le_div (hp i)).mpr (H.width i)
  · intro l hl k hk i _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (H.difference hu hu ht hl hk i) (hp i).le
  intro l hl k hk he
  apply sub_eq_zero.mp
  apply H.faithful _ (H.same hl hk).2
  ext i
  obtain ⟨a,ha⟩ := H.ker _ (H.same hl hk).2 i
  rw [ha]
  split
  · next hi =>
    have h := he i (mem_univ _)
    rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos (hp i),div_lt_iff₀ (hp i),
      one_mul,abs_sub_comm,← Pi.sub_apply,← map_sub,ha,if_pos hi,abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*m)] at h
    have ha0 : a = 0 := by
      by_contra hn
      exact h.not_ge ((show (L i:ℝ) ≤ 2*m by exact_mod_cast H.small i hi).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hn)))
    simp [ha0]
  · rfl

lemma total_bound (ht : t ∈ T) :
    (∑ u ∈ U, ((active ψ g S B u t).card:ℝ)) ≤ ∏ i, 2 * W i := by
  rw [← Nat.cast_sum,← card_sigma (σ:=fun _ => P) U (fun u => active ψ g S B u t)]
  apply packing _ _ (fun x i => (x.1.2 i:ℝ) - f x.2 i) _ (fun i _ => H.width_one i)
  · intro x hx y hy i _
    obtain ⟨hu,hl⟩ := mem_sigma.mp hx
    obtain ⟨hv,hk⟩ := mem_sigma.mp hy
    exact H.difference hu hv ht hl hk i
  intro x hx y hy he
  obtain ⟨hu,hl⟩ := mem_sigma.mp hx
  obtain ⟨hv,hk⟩ := mem_sigma.mp hy
  have h i := H.separate hu hv hl hk i (he i (mem_univ _))
  have hz : x.2 = y.2 := sub_eq_zero.mp (H.faithful _ (H.same hl hk).2 (by
    rw [map_sub,sub_eq_zero]; exact funext fun i => (h i).2))
  exact Sigma.ext (Prod.ext (H.same hl hk).1 (funext fun i => (h i).1)) (heq_of_eq hz)

end Layout
end Bukh.Rank.Moving
