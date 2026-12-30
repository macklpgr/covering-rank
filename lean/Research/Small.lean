import Research.Normalize

/-!
An unconditional application for very small doubling. The intersection
argument is the usual three-halves lemma, as in mathlib's multiplicative
`Finset.invMulSubgroup` (Combinatorics/Additive/VerySmallDoubling).
-/

noncomputable section
namespace Bukh.Rank
open Finset
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {A : Finset G}

lemma doubling_eq [DecidableEq G] (A : Finset G) :
    doubling A = ((A + A).card : ℝ) / A.card := by
  rw [Finset.add_def, doubling]
  congr 4
  exact Subsingleton.elim _ _

private theorem difference_closed [DecidableEq G] (h : 2 * (A + A).card < 3 * A.card) :
    ∀ x ∈ A - A, ∀ y ∈ A - A, x - y ∈ A - A := by
  let B := fun x => A.filter (fun a => a+x ∈ A)
  have major (x : G) (hx : x ∈ A - A) : A.card < 2 * (B x).card := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    have hs : ({a}+A) ∪ ({b}+A) ⊆ A + A :=
      union_subset (add_subset_add (singleton_subset_iff.mpr ha) Subset.rfl)
        (add_subset_add (singleton_subset_iff.mpr hb) Subset.rfl)
    have hi : (({a}+A) ∩ ({b}+A)).card ≤ (B (a-b)).card := by
      apply card_le_card_of_injOn (fun z => z-a) _ (fun _ _ _ _ h => sub_left_injective h)
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      obtain ⟨c,hc,u,hu,rfl⟩ := mem_add.mp hz₁
      obtain rfl := mem_singleton.mp hc
      obtain ⟨d,hd,v,hv,he⟩ := mem_add.mp hz₂
      obtain rfl := mem_singleton.mp hd
      apply mem_filter.mpr
      refine ⟨by simpa using hu,?_⟩
      rw [← he, sub_add_sub_cancel, add_sub_cancel_left]
      exact hv
    have he := card_union_add_card_inter ({a}+A) ({b}+A)
    rw [card_singleton_add,card_singleton_add] at he
    have := card_le_card hs
    omega
  intro x hx y hy
  have hb : B x ∪ B y ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hxy : (B x ∩ B y).Nonempty := by
    rw [← card_pos]
    have := card_le_card hb
    have := card_union_add_card_inter (B x) (B y)
    have := major x hx
    have := major y hy
    omega
  obtain ⟨t,ht⟩ := hxy
  obtain ⟨hx',hy'⟩ := mem_inter.mp ht
  exact mem_sub.mpr ⟨_,(mem_filter.mp hx').2,_,(mem_filter.mp hy').2,add_sub_add_left_eq_sub _ _ _⟩

/-- A finite-set case of the size and properness conclusion, with no
external input. Strict inequality matters in the difference-set argument. -/
theorem very_small_doubling (ha : A.Nonempty) (hk : doubling A < 3 / 2)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (S Q : Finset G) (d : ℕ), Covers A S Q ∧ ProperBox Q d m ∧
      d ≤ 1 ∧ Q.card ≤ A.card ∧ S.card ≤ 108*m := by
  classical
  have ha' := card_pos.mpr ha
  rw [doubling_eq, div_lt_iff₀ (by exact_mod_cast ha' : 0 < (A.card:ℝ))] at hk
  have h : 2 * (A+A).card < 3 * A.card := by
    exact_mod_cast (show 2 * ((A+A).card:ℝ) < 3 * A.card by linarith)
  let P := A - A
  have h0 : (0 : G) ∈ P := ha.zero_mem_sub
  have hsub := difference_closed h
  have hneg (x : G) (hx : x ∈ P) : -x ∈ P := by simpa using hsub _ h0 x hx
  let H : AddSubgroup G := {
    carrier := P
    zero_mem' := h0
    neg_mem' := fun {x} => hneg x
    add_mem' := fun {x y} hx hy => by simpa using hsub x hx _ (hneg y hy)
  }
  have hp : ProperBox P 0 1 := by
    refine ⟨H,P.finite_toSet,Fin.elim0,0,fun i => Fin.elim0 i,?_,?_⟩
    · intro a
      constructor
      · exact fun hx => ⟨a,hx,0,fun i => Fin.elim0 i,by simp⟩
      · rintro ⟨y,hy,z,_,rfl⟩
        simpa using (show y ∈ P from hy)
    · intro y _ y' _ z z' _ _ he
      exact ⟨by simpa using he,Subsingleton.elim _ _⟩
  have hsize : P.card ≤ 3*A.card := by
    apply Nat.le_of_mul_le_mul_right _ ha'
    apply (ruzsa_triangle_inequality_sub_add_add A A A).trans
    nlinarith only [Nat.mul_le_mul h.le h.le, Nat.zero_le (A.card * A.card)]
  obtain ⟨a,ha₀⟩ := id ha
  have hc : Covers A {a} P := fun x hx => ⟨a,mem_singleton_self _,x-a,sub_mem_sub hx ha₀,
    (add_sub_cancel _ _).symm⟩
  obtain ⟨S,Q,d,hc',hq,hd,hs,hcnt⟩ := normalize_cover ha hc hp (by decide : 0 ≤ 1)
    le_rfl hm
  refine ⟨S,Q,d,hc',hq,hd,hs,Nat.le_of_mul_le_mul_right (hcnt.trans ?_) ha'⟩
  rw [card_singleton, one_mul, mul_one, pow_one, pow_one]
  nlinarith only [Nat.mul_le_mul_left m hsize]

end Bukh.Rank
