import Research.InnerResidues
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! A large integer box inside the finite trace of a symmetric convex set.
We divide the dyadic lengths by one more than the ambient rank and discard
the axes of radius zero. -/

noncomputable section
namespace Bukh.Rank.Inner
open Finset
open scoped Pointwise

variable {d : ℕ} {L E : Type} [AddCommGroup L] [AddCommGroup E] [Module ℝ E]

/-- The integer points of an origin-symmetric convex set, specified by an
additive coordinate map. Finiteness concerns the preimage in the lattice. -/
structure Body (L E : Type) [AddCommGroup L] [AddCommGroup E] [Module ℝ E] where
  u : L →+ E
  region : Set E
  convex : Convex ℝ region
  zero : 0 ∈ region
  symm : ∀ x ∈ region, -x ∈ region
  points : Finset L
  mem : ∀ x, x ∈ points ↔ u x ∈ region

namespace Body
variable (B : Body L E)

private lemma scale {x : E} (hx : x ∈ B.region) {t : ℝ} (ht : |t| ≤ 1) :
    t • x ∈ B.region := by
  rcases le_total 0 t with hn|hn
  · exact B.convex.smul_mem_of_zero_mem B.zero hx ⟨hn, (abs_le.mp ht).2⟩
  · have hh := B.convex.smul_mem_of_zero_mem B.zero (B.symm _ hx)
      (show -t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith [(abs_le.mp ht).1]⟩)
    simpa using hh

private lemma half (x : L) (h : (2:ℕ) • x ∈ B.points) : x ∈ B.points := by
  have hm := B.scale ((B.mem _).mp h) (show |(2:ℝ)⁻¹| ≤ 1 by norm_num)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hm
  exact (B.mem x).mpr (by simpa using hm)

private lemma average (x y : E) (hx : x ∈ B.region) (hy : y ∈ B.region) :
    (2:ℝ)⁻¹ • (x+y) ∈ B.region := by
  simpa only [midpoint_eq_smul_add, invOf_eq_inv] using B.convex.midpoint_mem hx hy

private lemma four [DecidableEq L] {x y z : L}
    (hx : x ∈ B.points + B.points) (hy : y ∈ B.points + B.points)
    (he : (4:ℕ) • z = x-y) : z ∈ B.points := by
  have hmid (a : L) (ha : a ∈ B.points + B.points) : (2:ℝ)⁻¹ • B.u a ∈ B.region := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp ha
    rw [map_add]
    exact B.average _ _ ((B.mem _).mp hu) ((B.mem _).mp hv)
  have h := B.average _ _ (hmid x hx) (B.symm _ (hmid y hy))
  rw [← sub_eq_add_neg, ← smul_sub, ← map_sub, ← he, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul] at h
  exact (B.mem z).mpr (by norm_num at h; exact h)

/-- A symmetric average of points on the chosen axes gives every parameter
tuple in the integer box. -/
private lemma inside {r : ℕ} {v : Fin r → L} {a : Fin r → ℕ} {z : Grid r}
    (ha : ∀ i, 0 < a i ∧ a i • v i ∈ B.points)
    (hz : ∀ i, r * (z i).natAbs ≤ a i) : ∑ i, z i • v i ∈ B.points := by
  apply (B.mem _).mpr
  rw [map_sum]
  by_cases h : r = 0
  · subst r; simpa using B.zero
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  let w := fun i => ((r:ℝ) * z i / a i) • B.u (a i • v i)
  have hw (i : Fin r) : w i ∈ B.region := by
    have hp : 0 < (a i : ℝ) := by exact_mod_cast (ha i).1
    apply B.scale ((B.mem _).mp (ha i).2)
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hr, div_le_one hp, ← Int.cast_abs,
      ← Int.natCast_natAbs]
    exact_mod_cast hz i
  have hm := B.convex.sum_mem (t := univ) (w := fun _ : Fin r => (r:ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hr.ne']) (fun i _ => hw i)
  have he (i : Fin r) : (r:ℝ)⁻¹ • w i = B.u (z i • v i) := by
    have hp : 0 < (a i : ℝ) := by exact_mod_cast (ha i).1
    unfold w
    rw [map_zsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
      smul_smul, smul_smul]
    congr 1
    field_simp
  simpa only [he] using hm

end Body

private lemma radii_product {S : Finset (Grid d)} (hs : S.card ≤ d) (a : Grid d → ℕ) :
    let l := fun x => a x / (d+1)
    let T := S.filter fun x => 0 < l x
    4^d * (∏ x ∈ S, 2*a x) ≤ (8*(d+1))^d * ∏ x ∈ T, (2*l x+1) := by
  intro l T
  have he : ∏ x ∈ T, (2*l x+1) = ∏ x ∈ S, (2*l x+1) := by
    unfold T
    rw [prod_filter]
    apply prod_congr rfl
    intro x _
    split
    · rfl
    · next h => rw [Nat.eq_zero_of_not_pos h]; simp
  have hb (x : Grid d) : 2*a x ≤ 2*(d+1)*(2*l x+1) := by
    have h : a x < (d+1)*(l x+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
    nlinarith only [h, Nat.zero_le ((d+1)*l x)]
  have hp := prod_le_prod' (s := S) fun x _ => hb x
  rw [prod_mul_distrib (f := fun _ => 2*(d+1)), prod_const] at hp
  rw [he, show 8*(d+1) = 4*(2*(d+1)) by ring, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hs)))

/-- Inside a convex trace take an injectively parametrized integer box
whose cardinality controls that of the doubled trace. -/
theorem inner_axes (B : Body (Grid d) E) :
    ∃ (r : ℕ) (l : Fin r → ℕ) (ψ : Grid r →+ Grid d),
      r ≤ d ∧ (∀ i, 0 < l i) ∧ Function.Injective ψ ∧
      (∀ z : Grid r, (∀ i, (z i).natAbs ≤ l i) → ψ z ∈ B.points) ∧
      (B.points + B.points).card ≤ (8*(d+1))^d * ∏ i, (2*l i+1) := by
  obtain ⟨S,a,_,hi,ha,hcount⟩ := dyadic_axes B.points B.half
  have hs : S.card ≤ d := by
    simpa [Module.finrank_pi] using hi.linearIndependent.fintype_card_le_finrank
  let b := fun x => a x / (d+1)
  let T := S.filter fun x => 0 < b x
  let r := T.card
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let v := fun i => (e i : Grid d)
  have hts : T ⊆ S := filter_subset _ _
  have hr : r ≤ d := (card_le_card hts).trans hs
  have hv (i : Fin r) : v i ∈ S := hts (e i).property
  have hli : LinearIndependent ℤ v :=
    lift_independent ((hi.mono (coe_subset.mpr hts)).linearIndependent.comp e e.injective)
  let ψ : Grid r →+ Grid d := AddMonoidHom.mk' (fun z => ∑ i, z i • v i)
    (by intro x y; simp only [Pi.add_apply, add_smul, sum_add_distrib])
  let l := fun i => b (v i)
  refine ⟨r, l, ψ, hr, fun i => (mem_filter.mp (e i).property).2, ?_, ?_, ?_⟩
  · intro z w he
    exact funext (Fintype.linearIndependent_iffₛ.mp hli z w he)
  · intro z hz
    apply B.inside (v := v) (a := a ∘ v) (z := z) (fun i => ha _ (hv i))
    intro i
    exact (Nat.mul_le_mul (hr.trans (Nat.le_succ _)) (hz i)).trans (Nat.mul_div_le _ _)
  · have hcount' : (B.points + B.points).card ≤ 4^d * (∏ x ∈ S, 2*a x) := by
      apply count_four
      intro Y hY
      apply hcount
      intro x hx y hy
      obtain ⟨u,hu,w,hw,he⟩ := hY x hx y hy
      exact B.four hu hw he
    have he : ∏ i, (2*l i+1) = ∏ x ∈ T, (2*b x+1) := by
      rw [← prod_attach T (fun x => 2*b x+1)]
      simp only [attach_eq_univ]
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [he]
    exact hcount'.trans (radii_product hs a)

end Bukh.Rank.Inner
