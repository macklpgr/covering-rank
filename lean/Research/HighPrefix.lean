import Research.Angular

/-! Choosing the marked circle coordinates from the whole support suffices for
all the superlevel sets. Each prefix then has a single fibre of the original
support on which the marked projection is large. -/

noncomputable section
namespace Bukh.Rank.Angular
open Finset Compression Function
open scoped Classical

variable {C : Type} {r e : ℕ} {P : Finset (Grid r)} {x : Grid r}
  {axes : List (Fin r)} {I J : Finset (Fin r)}

/-- Compressions do not introduce new tuples on the untouched coordinates. -/
private lemma pull_back (hx : x ∈ run axes P) :
    ∃ y ∈ P, ∀ i ∉ axes, y i = x i := by
  induction axes generalizing P with
  | nil => exact ⟨x, hx, fun _ _ => rfl⟩
  | cons j tail ih =>
    obtain ⟨y,hy,he⟩ := ih (P := compress j P) hx
    obtain ⟨h₀,hy⟩ := mem_compress.mp hy
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (line j P y).card by omega)
    refine ⟨update y j u,mem_line.mp hu,?_⟩
    intro i hi
    rw [update_of_ne (show i ≠ j from fun h => hi (List.mem_cons.mpr (.inl h)))]
    exact he i (fun h => hi (List.mem_cons_of_mem _ h))

/-- A compression along the fibre acts internally to it. -/
private lemma localize (p : Grid r → Prop) [DecidablePred p]
    (hp : ∀ i ∈ axes, ∀ y, p y → ∀ t, p (update y i t)) :
    (run axes P).filter p ⊆ run axes (P.filter p) := by
  induction axes generalizing P with
  | nil => exact Subset.rfl
  | cons i tail ih =>
    rw [run_cons,run_cons]
    refine (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))).trans (run_mono _ ?_)
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨h₀,h₁⟩ := mem_compress.mp hy
    have hl : line i P y ⊆ line i (P.filter p) y := by
      intro t ht
      exact mem_line.mpr (mem_filter.mpr ⟨mem_line.mp ht,
        hp i (List.mem_cons_self ..) y hy' t⟩)
    exact mem_compress.mpr ⟨h₀, h₁.trans_le (Int.ofNat_le.mpr (card_le_card hl))⟩

/-- Lower all the marked coordinates independently. The empty projection
has one point even when the threshold is zero. -/
private lemma marked_projection (hx : x ∈ run axes P)
    (hj : ∀ i ∈ J, i ∈ axes ∧ (e:ℤ) ≤ x i) :
    e ^ J.card ≤ (P.image (project J)).card := by
  refine le_trans ?_ (project_run axes J P)
  let f (a : J → Fin e) (i : Fin r) : ℤ := if h : i ∈ J then (a ⟨i,h⟩).val else x i
  have hf (a : J → Fin e) : f a ∈ run axes P := by
    have hpartial (L : Finset (Fin r)) (hL : L ⊆ J) :
        (fun i => if i ∈ L then f a i else x i) ∈ run axes P := by
      induction L using Finset.induction_on with
      | empty => simpa using hx
      | @insert i L hi ih =>
        have hij := hL (mem_insert_self i L)
        obtain ⟨ha,he⟩ := hj i hij
        have hle : f a i ≤ x i := by
          rw [show f a i = (a ⟨i,hij⟩).val by simp [f,hij]]
          exact (Int.ofNat_le.mpr (a ⟨i,hij⟩).isLt.le).trans he
        have ht := (DownAt.run axes (Or.inl ha) _
          (ih (fun _ h => hL (mem_insert_of_mem h)))).2 (f a i)
            (by simp [f,hij]) (by simpa [hi] using hle)
        convert ht using 1
        ext j
        by_cases hj' : j = i
        · simp [hj']
        · simp [hj']
    have heq : (fun i => if i ∈ J then f a i else x i) = f a := by
      ext i
      by_cases hi : i ∈ J <;> simp [f,hi]
    exact heq ▸ hpartial J Subset.rfl
  have hcard : (univ : Finset (J → Fin e)).card = e ^ J.card := by
    simp
  rw [← hcard]
  apply card_le_card_of_injOn (fun a => project J (f a))
  · exact fun a _ => mem_image_of_mem _ (hf a)
  intro a _ b _ heq
  funext i
  apply Fin.ext
  simpa [project,f,i.property] using congrFun heq i.val

/-- The positions of a single coset, without the coset label. -/
def support (U : Finset (C × Grid r)) (c : C) : Finset (Grid r) :=
  (U.filter fun u => u.1 = c).image Prod.snd

lemma mem_support {U : Finset (C × Grid r)} {c : C} :
    x ∈ support U c ↔ (c,x) ∈ U := by
  constructor
  · intro h
    obtain ⟨⟨a,y⟩,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hac,rfl⟩ := mem_filter.mp ha
    exact hac
  · intro h
    exact mem_image.mpr ⟨(c,x), mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- One set of marks works for every prefix. The coset may also be kept
fixed, since it is chosen before the cut between the two blocks. -/
theorem high_prefix {U : Finset (C × Grid r)} (hu : U.Nonempty)
    (axes : List (Fin r)) (hn : axes.Nodup) (I : Finset (Fin r)) (e : ℕ) :
    ∃ J ⊆ I, (∀ c, ∀ y ∈ run axes (support U c), (high I e y).card ≤ J.card) ∧
      ∃ c : C, ∀ first last : List (Fin r), first ++ last = axes →
        ∃ (z : Grid r) (E : Finset (Grid r)), E.Nonempty ∧
          (∀ y ∈ E, (c,y) ∈ U ∧ ∀ i ∉ first, y i = z i) ∧
          e ^ (J ∩ first.toFinset).card ≤ (E.image (project (J ∩ first.toFinset))).card := by
  let good := univ.filter fun J => ∃ c : C, ∃ y ∈ run axes (support U c), high I e y = J
  have hg : good.Nonempty := by
    obtain ⟨⟨a,y⟩,hy⟩ := hu
    have h : (support U a).Nonempty := ⟨y, mem_support.mpr hy⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (run axes (support U a)).card by
      rw [card_run]; exact card_pos.mpr h)
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,a,z,hz,rfl⟩⟩
  obtain ⟨J,hJ,hmax⟩ := good.exists_max_image card hg
  obtain ⟨c,x,hx,rfl⟩ := (mem_filter.mp hJ).2
  refine ⟨_,filter_subset _ _,fun a y hy =>
    hmax _ (mem_filter.mpr ⟨mem_univ _,a,y,hy,rfl⟩),c,?_⟩
  intro first last hh
  subst axes
  rw [show run (first ++ last) (support U c) = run last (run first (support U c)) by
    simp only [run,List.foldl_append]] at hx
  obtain ⟨z,hz,hzx⟩ := pull_back hx
  let p := fun y : Grid r => ∀ i ∉ first, y i = z i
  let E := (support U c).filter p
  have hz' : z ∈ run first E := by
    refine localize p ?_ (mem_filter.mpr ⟨hz,fun _ _ => rfl⟩)
    intro i hi y hy t j hj
    rw [update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi))]
    exact hy j hj
  have hne : E.Nonempty := by
    apply card_pos.mp
    rw [← card_run first E]
    exact card_pos.mpr ⟨z,hz'⟩
  refine ⟨z,E,hne,fun y hy =>
    ⟨mem_support.mp (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩,marked_projection hz' ?_⟩
  intro i hi
  obtain ⟨hi,hf⟩ := mem_inter.mp hi
  have hf' := List.mem_toFinset.mp hf
  have hl : i ∉ last := fun h => (List.nodup_append.mp hn).2.2 i hf' i h rfl
  exact ⟨hf', (hzx i hl).symm ▸ (mem_filter.mp hi).2⟩

end Bukh.Rank.Angular
