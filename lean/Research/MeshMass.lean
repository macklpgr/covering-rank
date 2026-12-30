import Research.Mesh
import Research.Positions
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
A common choice of representative is used for every lift in a coset.
The output uses its own representative, with the change of representative
absorbed by the same mesh translation for every pair of cells of those
cosets. In particular the incidence bound counts an element of A+A once
per output position, irrespective of the number of pairs giving the sum.
-/
noncomputable section
namespace Bukh.Rank.Mesh

open Finset Angular
open scoped Classical Pointwise

variable {r m : ℕ} {G : Type} [AddCommGroup G] {A S : Finset G}
  {I : Finset (Fin r)} {L : Fin r → ℕ} {ε : ℝ}

abbrev Coset (F : Frame G r) := G ⧸ (Dual.psi F).range

variable {F : Frame G r} {f : Grid r × F.H →+ (Fin r → ℝ)}

/-- A single section of the quotient map and the two associated types of
lifts, for points and for differences of representatives. -/
private lemma representatives (F : Frame G r) :
    ∃ (g : Coset F → G) (c : G →+ Coset F) (p : G → Grid r × F.H)
      (t : Coset F → Coset F → Grid r × F.H),
      (∀ a, QuotientAddGroup.mk (g a) = a) ∧
      (∀ a, c (g a) = a) ∧ (∀ a, c (Dual.psi F a) = 0) ∧
      (∀ x, g (c x) + Dual.psi F (p x) = x) ∧
      ∀ a b, g (a+b) + Dual.psi F (t a b) = g a + g b := by
  let g : Coset F → G := fun a => a.out
  let c := QuotientAddGroup.mk' (Dual.psi F).range
  have hg (a : Coset F) : c (g a) = a := QuotientAddGroup.out_eq' a
  have h (x : G) : ∃ p, g (c x) + Dual.psi F p = x := by
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq.mp (hg (c x))
    exact ⟨p, by rw [hp, add_neg_cancel_left]⟩
  choose p hp using h
  refine ⟨g,c,p,fun a b => p (g a + g b),hg,hg,?_,hp,?_⟩
  · intro a
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  · intro a b
    simpa only [map_add, hg] using hp (g a + g b)

private abbrev Index (F : Frame G r) := Coset F × Grid r

private lemma inputs
    (hm : 0 < m) (hL : ∀ i, 0 < L i) (hper : ∀ i ∈ I, L i ≤ 2*m)
    (hsur : ∀ k : Grid r, ∃ p ∈ (Dual.psi F).ker, ∀ i, f p i =
      if i ∈ I then 2*(m:ℝ)*(k i:ℝ) else 0)
    (g : Coset F → G) (c : G →+ Coset F) (p : G → Grid r × F.H)
    (hp : ∀ x, g (c x) + Dual.psi F (p x) = x)
    (hS : S ⊆ A) (hsize : (1-ε/32)*A.card ≤ (S.card:ℝ)) :
    ∃ (U : Finset (Index F)) (B : Index F → Finset (Grid r × F.H)),
      (∀ u ∈ U, ∀ i ∈ I, 0 ≤ u.2 i ∧ u.2 i < (↑(2*m : ℕ):ℤ)) ∧
      (∀ u ∈ U, (B u).Nonempty) ∧
      (∀ u ∈ U, ∀ q ∈ B u, g u.1 + Dual.psi F q ∈ S ∧ Inside L u.2 (f q)) ∧
      InputMass A F U (fun _ => (∏ i, (L i:ℝ))⁻¹) (fun u => g u.1) B ε := by
  let R (x : G) := slots I m L (anchor (f (p x)))
  let D (x : G) := (R x).image fun y => (c x,y)
  let U := S.biUnion D
  let W (u : Index F) := S.filter fun x => u ∈ D x
  have hW (x : G) (u : Index F) (hx : x ∈ W u) :
      ∃ q, g u.1 + Dual.psi F q = x ∧ Inside L u.2 (f q) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).2
    obtain ⟨q,hq,hi⟩ := slot_lift hsur (p x) hy
    exact ⟨q,by rw [hq]; exact hp x,hi⟩
  choose! q hq using hW
  let B (u : Index F) := (W u).image fun x => q x u
  have hb (u : Index F) : points F (fun u => g u.1) B u = W u := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact (hq z u hz).1.symm ▸ hz
    · intro hx
      exact mem_image.mpr ⟨q x u, mem_image_of_mem _ hx, (hq x u hx).1⟩
  refine ⟨U,B,?_,?_,?_,S,hS,hsize,?_,?_⟩
  · intro u hu
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact slots_period hm _ _ hy
  · intro u hu
    obtain ⟨x,hx,hxu⟩ := mem_biUnion.mp hu
    exact ⟨q x u, mem_image_of_mem (fun x => q x u) (mem_filter.mpr ⟨hx,hxu⟩ : x ∈ W u)⟩
  · intro u _ a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨by rw [(hq x u hx).1]; exact (mem_filter.mp hx).1, (hq x u hx).2⟩
  · intro u _
    rw [hb]
    exact filter_subset _ _
  intro x hx
  have he : (U.filter fun u => x ∈ points F (fun u => g u.1) B u) = D x := by
    ext u
    rw [mem_filter,hb]
    exact ⟨fun h => (mem_filter.mp h.2).2,
      fun h => ⟨mem_biUnion.mpr ⟨x,hx,h⟩,mem_filter.mpr ⟨hx,h⟩⟩⟩
  have hd : (D x).card = ∏ i, L i := by
    unfold D R
    rw [card_image_iff.mpr,slots_card hper]
    exact fun _ _ _ _ h => congrArg Prod.snd h
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,hd,Nat.cast_prod]
  exact mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hL i).ne')

private lemma outputs
    (hint : ∀ p ∈ (Dual.psi F).ker, ∀ i, ∃ a : ℤ, f p i =
      if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0)
    (g : Coset F → G) (c : G →+ Coset F) (p : G → Grid r × F.H)
    (t : Coset F → Coset F → Grid r × F.H)
    (hg : ∀ a, c (g a) = a) (hc : ∀ a, c (Dual.psi F a) = 0)
    (hp : ∀ x, g (c x) + Dual.psi F (p x) = x)
    (ht : ∀ a b, g (a+b) + Dual.psi F (t a b) = g a + g b)
    {U : Finset (Index F)} {B : Index F → Finset (Grid r × F.H)}
    (hu : ∀ u ∈ U, ∀ q ∈ B u, g u.1 + Dual.psi F q ∈ A ∧ Inside L u.2 (f q)) :
    ∃ (V : Finset (Index F)) (Y : Index F → Finset G) (shift : Coset F → Coset F → Grid r),
      (∀ a ∈ U, ∀ b ∈ U, ∀ y : Index F, y.1 = a.1+b.1 ∧
        (∃ z ∈ cube r 2, y.2 = wrap I m (a.2+b.2+z+shift a.1 b.1)) →
        y ∈ V ∧ points F (fun u => g u.1) B a + points F (fun u => g u.1) B b ⊆ Y y) ∧
      (∀ y ∈ V, Y y ⊆ A+A) ∧
      ∀ x ∈ A+A, (V.filter fun y => x ∈ Y y).card ≤ ∏ i, (2*L i+2) := by
  let shift (a b : Coset F) := anchor (f (t a b))
  let Z (a b : Index F) (z : Grid r) : Index F :=
    (a.1+b.1,wrap I m (a.2+b.2+z+shift a.1 b.1))
  let V := U.biUnion fun a => U.biUnion fun b => (cube r 2).image (Z a b)
  let R (x : G) := slots I m (fun i => 2*L i+2) (anchor (f (p x))+1)
  let Y (y : Index F) := (A+A).filter fun x => y.1 = c x ∧ y.2 ∈ R x
  refine ⟨V,Y,shift,?_,fun _ _ => filter_subset _ _,?_⟩
  · rintro a ha b hb y ⟨hy,z,hz,hy'⟩
    refine ⟨mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,mem_image.mpr
      ⟨z,hz,Prod.ext hy.symm hy'.symm⟩⟩⟩,?_⟩
    intro x hx
    obtain ⟨x₁,hx₁,x₂,hx₂,rfl⟩ := mem_add.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx₁
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx₂
    obtain ⟨h₁,hq'⟩ := hu a ha q hq
    obtain ⟨h₂,hu''⟩ := hu b hb u hu'
    let w := g a.1 + Dual.psi F q + (g b.1 + Dual.psi F u)
    have hw : c w = a.1+b.1 := by simp only [w,map_add,hg,hc,add_zero]
    refine mem_filter.mpr ⟨add_mem_add h₁ h₂,hy.trans hw.symm,?_⟩
    change y.2 ∈ R w
    rw [hy']
    apply sum_slots hint hq' hu'' hz (t := t a.1 b.1)
    apply add_left_cancel (a := g (a.1+b.1))
    have hp' := hp w
    rw [hw] at hp'
    rw [hp',map_add,map_add,add_comm _ (Dual.psi F (t a.1 b.1)), ← add_assoc, ht]
    exact add_add_add_comm _ _ _ _
  intro x _
  have hs : (V.filter fun y => x ∈ Y y) ⊆ (R x).image fun u => (c x,u) := by
    intro y hy
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hy).2
    exact mem_image.mpr ⟨y.2,h₂,Prod.ext h₁.symm rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans
    (card_image_le.trans_eq (card_digits (fun i => 2*L i+2))))

/-- A finite mesh for all retained elements and all their sums.
The input mass is exact. The output discrepancy has two extra cells
in each coordinate, to be absorbed in the mesh precision. -/
theorem cells (F : Frame G r) (I : Finset (Fin r)) (m : ℕ) (L : Fin r → ℕ)
    (f : Grid r × F.H →+ (Fin r → ℝ)) (hm : 0 < m) (hL : ∀ i, 0 < L i)
    (hper : ∀ i ∈ I, L i ≤ 2*m)
    (hsur : ∀ k : Grid r, ∃ p ∈ (Dual.psi F).ker, ∀ i, f p i =
      if i ∈ I then 2*(m:ℝ)*(k i:ℝ) else 0)
    (hint : ∀ p ∈ (Dual.psi F).ker, ∀ i, ∃ a : ℤ, f p i =
      if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0)
    {S A : Finset G} {ε : ℝ} (hS : S ⊆ A) (hsize : (1-ε/32)*A.card ≤ (S.card:ℝ)) :
    ∃ (U V : Finset (Coset F × Grid r)) (g : Coset F → G)
      (B : Coset F × Grid r → Finset (Grid r × F.H)) (Y : Coset F × Grid r → Finset G)
      (shift : Coset F → Coset F → Grid r),
      (∀ c, QuotientAddGroup.mk (g c) = c) ∧
      (∀ u ∈ U, ∀ i ∈ I, 0 ≤ u.2 i ∧ u.2 i < (↑(2*m : ℕ):ℤ)) ∧
      (∀ u ∈ U, (B u).Nonempty) ∧
      (∀ u ∈ U, ∀ p ∈ B u, g u.1 + Dual.psi F p ∈ S ∧
        ∀ i, (u.2 i:ℝ) ≤ f p i ∧ f p i < u.2 i + (L i:ℝ)) ∧
      InputMass A F U (fun _ => (∏ i, (L i:ℝ))⁻¹) (fun u => g u.1) B ε ∧
      (∀ a ∈ U, ∀ b ∈ U, ∀ y : Coset F × Grid r, y.1 = a.1+b.1 ∧
        (∃ z ∈ cube r 2, y.2 = wrap I m (a.2+b.2+z+shift a.1 b.1)) →
        y ∈ V ∧ points F (fun u => g u.1) B a + points F (fun u => g u.1) B b ⊆ Y y) ∧
      (∀ y ∈ V, Y y ⊆ A+A) ∧
      ∀ x ∈ A+A, (V.filter fun y => x ∈ Y y).card ≤ ∏ i, (2*L i+2) := by
  obtain ⟨g,c,p,t,hg,hg',hc,hp,ht⟩ := representatives F
  obtain ⟨U,B,h₁,h₂,h₃,h₄⟩ := inputs hm hL hper hsur g c p hp hS hsize
  obtain ⟨V,Y,shift,h₅,h₆,h₇⟩ := outputs hint g c p t hg' hc hp ht (U:=U) (B:=B)
    (fun u hu q hq => ⟨hS (h₃ u hu q hq).1,(h₃ u hu q hq).2⟩)
  exact ⟨U,V,g,B,Y,shift,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Bukh.Rank.Mesh
