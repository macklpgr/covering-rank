import Research.Pieces
import Research.FibreBound
import Mathlib.Data.Fin.Tuple.Sort

/-!
The first ordered list. Choose a largest short-coordinate fibre in
each retained piece. Its points are taken back to the ambient group
before applying the covering argument. The projected downset estimate
uses the translated copies of the original pieces as active lifts.
-/

noncomputable section
namespace Bukh.Rank
open Finset Real Prefix Compression FibreBound
open scoped Classical

variable {G : Type} [AddCommGroup G] {r m L : ℕ} {A T : Finset G} {ε δ : ℝ}
  {F : Frame G r} {S : G → Finset (Grid r × F.H)}

namespace Axis

private def count (F : Frame G r) (I : Finset (Fin r)) := ∏ i ∈ I, (2*F.l i+1)

private lemma count_pos (F : Frame G r) (I : Finset (Fin r)) : 0 < count F I :=
  prod_pos fun _ _ => Nat.succ_pos _

private lemma count_log (F : Frame G r) (I : Finset (Fin r)) :
    log (count F I : ℝ) = ∑ i ∈ I, log ((2*F.l i+1:ℕ):ℝ) := by
  rw [count,Nat.cast_prod,log_prod (fun i _ => by positivity)]

/-- The number of possible tuples on a chosen set of axes. -/
private lemma projection_width (hs : Pieces A T F ε S) {t : G} (ht : t ∈ T)
    (I : Finset (Fin r)) :
    ((S t).image fun a => project I a.1).card ≤ count F I := by
  let u (i : Fin r) := if i ∈ I then F.l i else 0
  let R := Fintype.piFinset fun i => Icc (-(u i:ℤ)) (u i:ℤ)
  have hR : R.card = count F I := by
    rw [Fintype.card_piFinset]
    have h (i : Fin r) :
        (Icc (-(u i:ℤ)) (u i:ℤ)).card = if i ∈ I then 2*F.l i+1 else 1 := by
      rw [Int.card_Icc]
      unfold u
      split <;> omega
    simp only [h]
    rw [prod_ite]
    simp [count]
  rw [← hR]
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := hs.bound t ht a ha i
  by_cases hi : i ∈ I
  · simp [project,u,hi]; omega
  · simp [project,u,hi]

private def fibre (I : Finset (Fin r)) (D : Finset (Grid r × F.H)) (x : Grid r) :=
  D.filter fun p => project I p.1 = x

/-- Choose maxima even for empty pieces. The loss in the comparison
with the whole piece is at most the product of the fixed widths. -/
private lemma maxima (hs : Pieces A T F ε S) (I : Finset (Fin r)) :
    ∃ param : G → Grid r, ∀ t ∈ T,
      (∀ x, (fibre I (S t) x).card ≤ (fibre I (S t) (param t)).card) ∧
      (S t).card ≤ count F I * (fibre I (S t) (param t)).card := by
  have peak (t : G) : ∃ x, ∀ y, (fibre I (S t) y).card ≤ (fibre I (S t) x).card := by
    let R := (S t).image fun a => project I a.1
    obtain ⟨x,_,hx⟩ := exists_max_image (insert 0 R) (fun x => (fibre I (S t) x).card)
      (insert_nonempty _ _)
    refine ⟨x,fun y => ?_⟩
    by_cases h : (fibre I (S t) y).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact hx y (mem_insert_of_mem (mem_image.mpr ⟨p,hp,he⟩))
    · simp [not_nonempty_iff_eq_empty.mp h]
  choose param hp using peak
  refine ⟨param,fun t ht => ⟨hp t,?_⟩⟩
  let R := (S t).image fun a => project I a.1
  have he : (S t).card = ∑ x ∈ R, (fibre I (S t) x).card :=
    card_eq_sum_card_image _ _
  rw [he]
  exact (sum_le_card_nsmul R _ _ (fun x _ => hp t x)).trans
    (Nat.mul_le_mul_right _ (projection_width hs ht I))

variable {first : List (Fin r)} {I J : Finset (Fin r)}
  {B : Finset (Grid r × F.H)} {active : G → Finset (Grid r × F.H)}

private def lifts (S active : G → Finset (Grid r × F.H)) :
    Lifts G (Grid r × F.H) F.H r :=
  ⟨active, fun t l => (S t).image fun a => l + a⟩

private lemma shift_visible (hi : first.toFinsetᶜ = I) (J : Finset (Fin r)) (l a : Grid r) :
    project (I \ J) l + project (I \ J) a = visible first J (l+a) := by
  rw [visible,short,hi]
  ext i
  by_cases hi' : i ∈ I <;> by_cases hj : i ∈ J <;> simp [project,hi',hj]

private lemma translated_width (hs : Pieces A T F ε S) (hi : first.toFinsetᶜ = I)
    {t : G} (ht : t ∈ T) (l : Grid r × F.H) :
    (permitted (lifts S active) first J t l).card ≤ count F (I \ J) := by
  refine le_trans ?_ (projection_width hs ht (I \ J))
  refine card_le_card_of_injOn (fun z => z - project (I \ J) l.1) ?_
    (fun _ _ _ _ h => sub_left_injective h)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  refine mem_image.mpr ⟨a,ha,?_⟩
  change _ = visible first J (l.1 + a.1) - _
  rw [← shift_visible hi,add_sub_cancel_left]

private lemma translated_fibre (hi : first.toFinsetᶜ = I)
    (t : G) (l : Grid r × F.H) (x : Grid r) :
    (((lifts S active).points t l).filter (fun p => short first p.1 = x)).card ≤
      (fibre I (S t) (x - project I l.1)).card := by
  refine le_trans (b := ((fibre I (S t) (x - project I l.1)).image (fun a => l+a)).card)
    (card_le_card ?_) card_image_le
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  refine mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,?_⟩,rfl⟩
  rw [← he,short,hi]
  ext i
  by_cases h : i ∈ I <;> simp [project,h]

/-- Bound the number of distinct values of any single long coordinate,
including all active lifts. -/
private lemma extent (hs : Pieces A T F ε S)
    (hcov : ∀ p ∈ B, ∃ t ∈ T, ∃ l ∈ active t, ∃ a ∈ S t, p = l + a)
    (hle : ∀ t ∈ T, (active t).card ≤ L) (i : Fin r) :
    (B.image fun p => p.1 i).card ≤ T.card * L * (2*F.l i+1) := by
  let R (l : Grid r × F.H) := Icc (l.1 i - F.l i) (l.1 i + F.l i)
  have hR (l : Grid r × F.H) : (R l).card = 2*F.l i+1 := by
    unfold R
    rw [Int.card_Icc]
    omega
  have h : (B.image fun p => p.1 i) ⊆ T.biUnion fun t => (active t).biUnion R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨t,ht,l,hl,a,ha,rfl⟩ := hcov p hp
    have hw := hs.bound t ht a ha i
    refine mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨l,hl,mem_Icc.mpr ?_⟩⟩
    simp only [Prod.fst_add,Pi.add_apply]
    omega
  rw [mul_assoc]
  refine (card_le_card h).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ ?_))
  intro t ht
  refine card_biUnion_le.trans ?_
  simp only [hR,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hle t ht)

private def density (A T P : Finset G) (ε : ℝ) : ℕ :=
  ⌈32 * (T.card:ℝ) * P.card / (ε * A.card)⌉₊

private lemma density_bound (ha : A.Nonempty) (hc : Covers A T (F.box F.l))
    (hε : 0 < ε) (hs : Pieces A T F ε S) {t : G}
    (ht : t ∈ T) (hne : (S t).Nonempty) :
    (F.box F.l).card ≤ density A T (F.box F.l) ε * (S t).card := by
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have ht' := (card_pos_of_cover ha hc).1
  have h : ((F.box F.l).card:ℝ) ≤ (density A T (F.box F.l) ε:ℝ) * (S t).card := by
    refine le_trans (b := (32*(T.card:ℝ)*(F.box F.l).card / (ε * A.card)) *
        (ε * A.card / (32 * T.card))) (le_of_eq (by field_simp)) ?_
    exact mul_le_mul (Nat.le_ceil _) (hs.large t ht hne) (by positivity) (by positivity)
  exact_mod_cast h

variable [Fintype F.H] {e : Fin m ↪ Fin r}

/-- The product of the long-coordinate ranges times the number of
short tuples has exactly the original box volume as its geometric
factor. This removes all dependence on the individual radii. -/
private lemma rectangle (hs : Pieces A T F ε S) (hi : first.toFinsetᶜ = I)
    (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hcov : ∀ p ∈ B, ∃ t ∈ T, ∃ l ∈ active t, ∃ a ∈ S t, p = l + a)
    (hle : ∀ t ∈ T, (active t).card ≤ L) (hp : 0 < T.card * L) :
    boxSize e B * count F I ≤ (T.card * L)^r * (F.box F.l).card := by
  have hm : m ≤ r := by simpa using Fintype.card_le_of_injective e e.injective
  have hH : Fintype.card F.H = F.hf.toFinset.card := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card F.H.carrier = _
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset F.hf.toFinset,F.hf.coe_toFinset]
  have hset : (univ : Finset (Fin m)).map e = first.toFinset := by
    ext i
    simp [he]
  have hside : (∏ i, (2*F.l (e i)+1)) * count F I = ∏ i, (2*F.l i+1) := by
    rw [count,← hi,← prod_mul_prod_compl first.toFinset (fun i => 2*F.l i+1),← hset,prod_map]
  have hh := prod_le_prod' (s := (univ : Finset (Fin m)))
    (fun i _ => extent hs hcov hle (e i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  rw [boxSize,F.card_box le_rfl,hH]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) ?_
  calc
    _ = (T.card * L)^m * (F.hf.toFinset.card * (∏ i, (2*F.l (e i)+1)) * count F I) := by
      ac_rfl
    _ ≤ _ := by
      rw [mul_assoc _ _ (count F I),hside]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hm)

/-- Supply all local hypotheses of the projected downset count. -/
private lemma data (ha : A.Nonempty) (hc : Covers A T (F.box F.l)) (hε : 0 < ε)
    (hs : Pieces A T F ε S) (hi : first.toFinsetᶜ = I)
    (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hcov : ∀ p ∈ B, ∃ t ∈ T, ∃ l ∈ active t, ∃ a ∈ S t, p = l + a)
    (hne : ∀ t ∈ T, (active t).Nonempty → (S t).Nonempty)
    (hle : ∀ t ∈ T, (active t).card ≤ L)
    {f : G → ℕ} (hmax : ∀ t ∈ T,
      (∀ x, (fibre I (S t) x).card ≤ f t) ∧ (S t).card ≤ count F I * f t) :
    Data first J e T f (count F (I \ J)) ((T.card * L)^r * density A T (F.box F.l) ε)
      B (lifts S active) := by
  constructor
  · intro p hp
    obtain ⟨t,ht,l,hl,a,ha,rfl⟩ := hcov p hp
    exact ⟨t,ht,l,hl,mem_image_of_mem _ ha⟩
  · intro t ht l _ x
    exact (translated_fibre hi t l x).trans ((hmax t ht).1 _)
  · intro t ht l _
    exact translated_width hs hi ht l
  intro t ht hm
  have hL : 0 < L := (card_pos.mpr hm).trans_le (hle t ht)
  have hT := card_pos.mpr (show T.Nonempty from ⟨t,ht⟩)
  refine Nat.le_of_mul_le_mul_right ?_ (count_pos F I)
  refine (rectangle hs hi he hcov hle (Nat.mul_pos hT hL)).trans ?_
  have h := density_bound ha hc hε hs ht (hne t ht hm)
  refine (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (hmax t ht).2))).trans_eq ?_
  ac_rfl

omit [Fintype F.H] in
private lemma expense {R : ℕ} {w z : ℝ} (hJ : J ⊆ I) (hm : m ≤ r)
    (hw : log (count F I : ℝ) = w) (hz : log (count F J : ℝ) = z)
    (hcost : (↑((2*(Nat.log 2 R + 1))^r) : ℝ) * L ≤ ε / (32 * 2^r) * exp δ) :
    (↑((2*(Nat.log 2 R + 1))^m * count F (I \ J)) : ℝ) * L ≤
      ε / (32 * 2^r) * exp (w-z+δ) := by
  have hb : 0 < (count F (I \ J) : ℝ) := by exact_mod_cast count_pos _ _
  have hj : 0 < (count F J : ℝ) := by exact_mod_cast count_pos _ _
  have he : count F (I \ J) * count F J = count F I := prod_sdiff hJ
  have h := log_mul hb.ne' hj.ne'
  rw [← Nat.cast_mul,he,hw,hz] at h
  have he' : exp (w-z) = (count F (I \ J) : ℝ) := by
    rw [← eq_sub_iff_add_eq.mpr h.symm, exp_log hb]
  rw [Nat.cast_mul,mul_right_comm,exp_add,he',mul_comm (count F (I \ J) : ℝ),← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hcost) hb.le
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by positivity) hm)) (by positivity)

/-- Apply the fibre estimate to one particular split in the chosen
compression order. The marks here lie only on the short axes. -/
private lemma one_prefix {Ω : Type} {U : Finset Ω} {μ : Ω → ℝ}
    {B : Ω → Finset (Grid r × F.H)} {q : ℕ} {w z : ℝ}
    (ha : A.Nonempty) (hc : Covers A T (F.box F.l)) (hε : 0 < ε)
    (hs : Pieces A T F ε S) (active : Ω → G → Finset (Grid r × F.H))
    (hμ : ∀ u ∈ U, 0 ≤ μ u)
    (hcov : ∀ u ∈ U, ∀ p ∈ B u, ∃ t ∈ T, ∃ l ∈ active u t, ∃ a ∈ S t, p = l + a)
    (hne : ∀ u ∈ U, ∀ t ∈ T, (active u t).Nonempty → (S t).Nonempty)
    (hle : ∀ u ∈ U, ∀ t ∈ T, (active u t).card ≤ L)
    (hM : ∀ t ∈ T, ∑ u ∈ U, μ u * (active u t).card ≤ (L:ℝ))
    (hcost : let R := (T.card * L)^r * density A T (F.box F.l) ε
      (↑((2*(Nat.log 2 R + 1))^r) : ℝ) * L ≤ ε / (32 * 2^r) * exp δ)
    (hi : first.toFinsetᶜ = I) (hJ : J ⊆ I) (hq : I.card = q)
    (hw : log (count F I : ℝ) = w) (hz : log (count F J : ℝ) = z)
    (hmark : ε * A.card / (32*2^r) ≤ ∑ u ∈ U, μ u * projectedCount first J (B u)) :
    AxisMass A T (F.box F.l) r q w z δ := by
  obtain ⟨param,hmax⟩ := maxima hs I
  let e := (first.toFinset.orderEmbOfFin rfl).toEmbedding
  have he : ∀ i, i ∈ first ↔ ∃ j, e j = i := by
    intro i
    change i ∈ first ↔ i ∈ Set.range (first.toFinset.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin,mem_coe,List.mem_toFinset]
  have hm : first.toFinset.card ≤ r := by simpa using card_le_univ first.toFinset
  let chosen (t : G) := (fibre I (S t) (param t)).image (fun p => t + Dual.psi F p)
  have hsub (t : G) : chosen t ⊆ (S t).image (fun p => t + Dual.psi F p) :=
    image_subset_image (filter_subset _ _)
  have hf (t : G) (ht : t ∈ T) : (chosen t).card = (fibre I (S t) (param t)).card :=
    hs.card_image ht (filter_subset _ _)
  refine axis_mass_of_lifts (W := fun u => lifts S (active u)) (α := ε/(32 * 2^r))
    (B := B) ha F I hq hw chosen param
    (fun t ht => (hsub t).trans (hs.subset t ht))
    (fun t ht t' ht' h => (hs.disjoint t ht t' ht' h).mono (hsub t) (hsub t'))
    ?_ he ?_ hμ (fun u hu => data ha hc hε hs hi he (hcov u hu) (hne u hu) (hle u hu) ?_)
    hM (by positivity) ?_ (expense hJ hm hw hz hcost)
  · intro t ht x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    refine ⟨_,a.2.property,_,hs.bound t ht a ha,?_,rfl⟩
    intro i hi'
    simpa [project,hi'] using congrFun he i
  · intro i hfi hji
    have hi' := hJ hji
    rw [← hi,mem_compl,List.mem_toFinset] at hi'
    exact hi' hfi
  · intro t ht
    rw [hf t ht]
    exact hmax t ht
  · rw [div_mul_eq_mul_div]
    exact hmark

private lemma initial_segment (σ : Equiv.Perm (Fin r)) (q : ℕ) :
    ((List.ofFn σ).drop q).reverse.toFinsetᶜ = (Dual.initial r q).image σ := by
  ext i
  have h : i ∈ (List.ofFn σ).drop q ↔ q ≤ (σ.symm i).val := by
    rw [List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [List.getElem_ofFn] at h
      rw [← h,Equiv.symm_apply_apply]
      exact Nat.le_add_right _ _
    · intro hq
      refine ⟨(σ.symm i).val - q, by rw [List.length_ofFn]; omega, ?_⟩
      rw [List.getElem_ofFn,← Equiv.eq_symm_apply]
      exact Fin.ext (Nat.add_sub_of_le hq)
  rw [mem_compl,List.mem_toFinset,List.mem_reverse,h,not_le,mem_image]
  exact ⟨fun hi => ⟨σ.symm i,Dual.mem_initial.mpr hi,σ.apply_symm_apply _⟩,
    by rintro ⟨j,hj,rfl⟩; rw [Equiv.symm_apply_apply]; exact Dual.mem_initial.mp hj⟩

private lemma initial_card {q : ℕ} (hq : q ≤ r) : (Dual.initial r q).card = q := by
  refine Eq.trans ?_ (card_range q)
  exact card_bij' (fun i _ => i.val)
    (fun i hi => (⟨i,(mem_range.mp hi).trans_le hq⟩ : Fin r))
    (fun _ hi => mem_range.mpr (Dual.mem_initial.mp hi))
    (fun _ hi => Dual.mem_initial.mpr (mem_range.mp hi))
    (fun _ _ => rfl) (fun _ _ => rfl)

end Axis

open Axis in
/-- The entire first-list clause of the cell estimates. The hypotheses
about the mesh are only incidence, pointwise multiplicity and integrated
multiplicity for active lifts of the retained translates. -/
theorem axis_prefixes {Ω : Type} [Fintype F.H] {U : Finset Ω} {μ : Ω → ℝ}
    {B : Ω → Finset (Grid r × F.H)}
    (ha : A.Nonempty) (hc : Covers A T (F.box F.l)) (hε : 0 < ε)
    (hs : Pieces A T F ε S) (active : Ω → G → Finset (Grid r × F.H))
    (hμ : ∀ u ∈ U, 0 ≤ μ u)
    (hcov : ∀ u ∈ U, ∀ p ∈ B u, ∃ t ∈ T, ∃ l ∈ active u t, ∃ a ∈ S t, p = l + a)
    (hne : ∀ u ∈ U, ∀ t ∈ T, (active u t).Nonempty → (S t).Nonempty)
    (hle : ∀ u ∈ U, ∀ t ∈ T, (active u t).card ≤ L)
    (hM : ∀ t ∈ T, ∑ u ∈ U, μ u * (active u t).card ≤ (L:ℝ))
    (hcost : let R := (T.card * L)^r * ⌈32 * (T.card:ℝ) * (F.box F.l).card / (ε * A.card)⌉₊
      (↑((2*(Nat.log 2 R + 1))^r) : ℝ) * L ≤ ε / (32 * 2^r) * exp δ) :
    ∃ axes : List (Fin r), (∀ i, i ∈ axes) ∧
      (∀ I : Finset (Fin r), (∀ first last : List (Fin r), first ++ last = axes →
        ∀ J ⊆ I, ε * A.card / (32*2^r) ≤ ∑ u ∈ U, μ u * projectedCount first J (B u)) →
        ∃ a : OrderData, part a.z a.n = I.card ∧
          ∀ q, 0 < q → q ≤ a.n →
            AxisMass A T (F.box F.l) r q (part a.c q) (seen a.c a.z q) δ) := by
  let f (i : Fin r) := log ((2*F.l i+1:ℕ):ℝ)
  let σ := Tuple.sort f
  refine ⟨(List.ofFn σ).reverse,?_,?_⟩
  · intro i
    rw [List.mem_reverse,List.mem_ofFn]
    exact ⟨σ.symm i,σ.apply_symm_apply _⟩
  intro marks hmark
  let K := marks.image σ.symm
  obtain ⟨a,ha',hz,hpref⟩ := order_of_monotone (f ∘ σ) K (Tuple.monotone_sort f)
    (fun _ => log_natCast_nonneg _)
  refine ⟨a,hz.trans (congrArg Nat.cast (card_image_of_injective _ σ.symm.injective)),?_⟩
  intro q _ hq
  rw [ha'] at hq
  let I := (Dual.initial r q).image σ
  let J := (K ∩ Dual.initial r q).image σ
  have hj : J ⊆ I := image_subset_image inter_subset_right
  have hm : J ⊆ marks := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hj).1
    rwa [Equiv.apply_symm_apply]
  have hsplit : ((List.ofFn σ).drop q).reverse ++ ((List.ofFn σ).take q).reverse =
      (List.ofFn σ).reverse := by rw [← List.reverse_append,List.take_append_drop]
  refine one_prefix ha hc hε hs active hμ hcov hne hle hM hcost
    (initial_segment σ q) hj ?_ ?_ ?_ (hmark _ _ hsplit J hm)
  · rw [card_image_of_injective _ σ.injective,initial_card hq]
  · rw [count_log,sum_image σ.injective.injOn,(hpref q hq).1]
    rfl
  · rw [count_log,sum_image σ.injective.injOn,(hpref q hq).2]
    rfl

end Bukh.Rank
