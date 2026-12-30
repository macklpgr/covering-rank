import Research.Downsets
import Research.Expansion
import Research.Savings

/-! Projected fibres in a moving window. At each height we compress the
long axes first. After deleting marked short axes we group the points by
the short coordinates still visible. We count the resulting unions in
the long coordinates and the height together. -/

noncomputable section
namespace Bukh.Rank.FibreBound
open Finset Compression Function
open scoped Classical

variable {d m : ℕ} {H : Type} [Fintype H]
variable {first : List (Fin d)} {J : Finset (Fin d)} {B : Finset (Grid d × H)}

/-- All short coordinates, with zeros in the positions of the long axes. -/
def short (first : List (Fin d)) : Grid d → Grid d := project first.toFinsetᶜ

/-- The short coordinates which remain after deleting `J`. -/
def visible (first : List (Fin d)) (J : Finset (Fin d)) (x : Grid d) :=
  short first (project Jᶜ x)

private lemma short_update {i : Fin d} (hi : i ∈ first) (x : Grid d) (t : ℤ) :
    short first (update x i t) = short first x := by
  ext j
  by_cases h : j = i
  · simp [short, project, h, hi]
  · simp [short, project, update_of_ne h]

private lemma same_short {x y : Grid d} (h : short first x = short first y) :
    visible first J x = visible first J y := by
  ext i
  have hi := congrFun h i
  by_cases hJ : i ∈ J
  · simp [visible, short, project, hJ]
  · simpa [visible, short, project, hJ] using hi

private lemma filter_run (axes : List (Fin d)) (h : ∀ i ∈ axes, i ∈ first)
    (A : Finset (Grid d)) (s : Grid d) :
    (run axes A).filter (fun x => short first x = s) ⊆
      run axes (A.filter fun x => short first x = s) := by
  induction axes generalizing A with
  | nil => exact Subset.rfl
  | cons i tail ih =>
    rw [run_cons, run_cons]
    refine (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _).trans (run_mono _ ?_)
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨h₀, hx⟩ := mem_compress.mp hx
    have hs : line i A x ⊆ line i (A.filter fun y => short first y = s) x := by
      intro t ht
      exact mem_line.mpr (mem_filter.mpr ⟨mem_line.mp ht,
        (short_update (h i (List.mem_cons_self ..)) x t).trans he⟩)
    exact mem_compress.mpr ⟨h₀, hx.trans_le (Int.ofNat_le.mpr (card_le_card hs))⟩

private def stack (n : ℕ) (S : ℕ → Finset (Grid d)) : Finset (ℕ × Grid d) :=
  (range n).biUnion fun k => {k} ×ˢ S k

private lemma mem_stack {n : ℕ} {S : ℕ → Finset (Grid d)} {p : ℕ × Grid d} :
    p ∈ stack n S ↔ p.1 < n ∧ p.2 ∈ S p.1 := by
  rcases p with ⟨a,b⟩
  simp [stack]

private lemma card_stack (n : ℕ) (S : ℕ → Finset (Grid d)) :
    (stack n S).card = ∑ k ∈ range n, (S k).card := by
  unfold stack
  rw [card_biUnion]
  · simp
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro p hi hj
    exact h ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))

private def fixed (first : List (Fin d)) (B : Finset (Grid d × H)) (s : Grid d) :=
  stack (Fintype.card H) (fun k => (run first (level B k)).filter fun x => short first x = s)

private lemma mem_fixed {s : Grid d} {p : ℕ × Grid d} :
    p ∈ fixed first B s ↔ p.1 < Fintype.card H ∧ p.2 ∈ run first (level B p.1) ∧
      short first p.2 = s := by
  simp only [fixed, mem_stack, mem_filter]

/-- Fixing all short parameters before compression bounds the corresponding
slice after the long compressions, counting all height levels. -/
private lemma fixed_card (first : List (Fin d)) (B : Finset (Grid d × H)) (s : Grid d) :
    (fixed first B s).card ≤ (B.filter fun p => short first p.1 = s).card := by
  rw [fixed, card_stack, ← sum_card_level]
  refine sum_le_sum (fun k _ => ?_)
  refine (card_le_card (filter_run first (fun _ h => h) (level B k) s)).trans ?_
  rw [card_run]
  apply card_le_card
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  apply mem_level.mpr
  refine (mem_level.mp hx).trans_le (card_le_card ?_)
  intro p hp
  obtain ⟨hp, hpx⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpx.symm ▸ he⟩, hpx⟩

omit [Fintype H] in
/-- A long coordinate lies in an initial interval whose length is at most
the original number of values on that axis. -/
private lemma extent {i : Fin d} (hi : i ∈ first) {z : Grid d} {k : ℕ}
    (hz : z ∈ run first (level B k)) :
    0 ≤ z i ∧ (z i).toNat < (B.image (fun p => p.1 i)).card := by
  let A := run first (level B k)
  obtain ⟨h₀, hd⟩ := DownAt.run first (Or.inl hi) z hz
  refine ⟨h₀, ?_⟩
  let f := fun t : ℕ => project {i} (update z i (t:ℤ))
  have hle : (z i).toNat + 1 ≤ (A.image (project {i})).card := by
    rw [← card_range ((z i).toNat + 1)]
    apply card_le_card_of_injOn f
    · intro t ht
      have := mem_range.mp ht
      exact mem_image_of_mem _ (hd _ (by positivity) (by omega))
    · intro t _ u _ he
      simpa [f, project] using congrFun he i
  refine hle.trans ((project_run first {i} _).trans ?_)
  let g := fun t : ℤ => update (0 : Grid d) i t
  refine le_trans (b := ((B.image fun p => p.1 i).image g).card)
    (card_le_card ?_) card_image_le
  intro x hx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  obtain ⟨p, hp⟩ := card_pos.mp ((Nat.zero_le k).trans_lt (mem_level.mp hw))
  obtain ⟨hpB, rfl⟩ := mem_filter.mp hp
  refine mem_image.mpr ⟨p.1 i, mem_image_of_mem (fun q => q.1 i) hpB, ?_⟩
  ext j
  by_cases h : j = i
  · simp [project, g, h]
  · simp [project, g, h]

variable {e : Fin m ↪ Fin d}

private def encode (e : Fin m ↪ Fin d) (p : ℕ × Grid d) : Fin (m+1) → ℕ :=
  Fin.cons (α := fun _ : Fin (m+1) => ℕ) p.1 (fun i => (p.2 (e i)).toNat)

/-- A coordinate decrease in the encoded fibre is a height decrease or
a decrease in one already compressed coordinate. -/
private lemma step_down (he : ∀ i, e i ∈ first) (s : Grid d) {z : Fin (m+1) → ℕ}
    (hz : z ∈ (fixed first B s).image (encode e)) (i : Fin (m+1)) (a : ℕ) (ha : a ≤ z i) :
    update z i a ∈ (fixed first B s).image (encode e) := by
  obtain ⟨⟨k,x⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨hk,hx,hs⟩ := mem_fixed.mp hp
  change k < _ at hk
  change x ∈ run first (level B k) at hx
  cases i using Fin.cases with
  | zero =>
    change a ≤ k at ha
    refine mem_image.mpr ⟨(a,x), mem_fixed.mpr ⟨ha.trans_lt hk,
      nested_compressions first B ha hx, hs⟩, ?_⟩
    ext j
    cases j using Fin.cases <;> simp [encode]
  | succ i =>
    simp only [encode, Fin.cons_succ] at ha
    obtain ⟨h₀,hd⟩ := DownAt.run first (Or.inl (he i)) x hx
    have hle : (a:ℤ) ≤ x (e i) := by omega
    refine mem_image.mpr ⟨(k, update x (e i) (a:ℤ)), mem_fixed.mpr
      ⟨hk, hd _ (by positivity) hle, (short_update (he i) _ _).trans hs⟩, ?_⟩
    ext j
    cases j using Fin.cases with
    | zero => simp [encode, update_of_ne (Ne.symm i.succ_ne_zero)]
    | succ j =>
      by_cases h : j = i
      · simp [encode, h]
      · simp [encode, h]

private lemma fixed_down (he : ∀ i, e i ∈ first) (s : Grid d) :
    ∀ z ∈ (fixed first B s).image (encode e), ∀ w, w ≤ z →
      w ∈ (fixed first B s).image (encode e) := by
  intro z hz w hw
  have hd (I : Finset (Fin (m+1))) :
      (fun i => if i ∈ I then w i else z i) ∈ (fixed first B s).image (encode e) := by
    induction I using Finset.induction_on with
    | empty => simpa using hz
    | @insert i I hi ih =>
      have h := step_down he s ih i (w i) (by simp [hi, hw i])
      convert h using 1
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
  simpa using hd univ

private def projected (first : List (Fin d)) (J : Finset (Fin d))
    (B : Finset (Grid d × H)) :=
  stack (Fintype.card H) (fun k => (run first (level B k)).image (project Jᶜ))

private lemma unpack {p : ℕ × Grid d} (hp : p ∈ projected first J B) :
    p.1 < Fintype.card H ∧
    ∃ x ∈ run first (level B p.1), project Jᶜ x = p.2 := by
  obtain ⟨hk,hx⟩ := mem_stack.mp hp
  exact ⟨hk,mem_image.mp hx⟩

private lemma kept {i : Fin d} (hJ : ∀ i ∈ first, i ∉ J) (hi : i ∈ first) (x : Grid d) :
    project Jᶜ x i = x i := by simp [project,hJ _ hi]

private def group (first : List (Fin d)) (J : Finset (Fin d)) (B : Finset (Grid d × H))
    (v : Grid d) := (projected first J B).filter fun p => short first p.2 = v

private lemma encode_inj (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hJ : ∀ i ∈ first, i ∉ J) (v : Grid d) :
    Set.InjOn (encode e) (group first J B v) := by
  intro p hp q hq h
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨_, x, hx, hx'⟩ := unpack hp
  obtain ⟨_, y, hy, hy'⟩ := unpack hq
  apply Prod.ext
  · exact congrFun h 0
  ext i
  by_cases hi : i ∈ first
  · obtain ⟨j, rfl⟩ := (he i).mp hi
    have h₁ := (DownAt.run first (Or.inl hi) x hx).1
    have h₂ := (DownAt.run first (Or.inl hi) y hy).1
    have heq := congrFun h j.succ
    rw [← hx', ← hy', kept hJ hi, kept hJ hi]
    simp only [encode, Fin.cons_succ, ← hx', ← hy', kept hJ hi] at heq
    omega
  · simpa [short, project, hi] using congrFun (hp'.trans hq'.symm) i

/-- Volume of an initial rectangle in the height and long coordinates.
The side lengths are counted before compression. -/
def boxSize (e : Fin m ↪ Fin d) (B : Finset (Grid d × H)) :=
  Fintype.card H * ∏ i, (B.image fun p => p.1 (e i)).card

private lemma group_card (he : ∀ i, i ∈ first ↔ ∃ j, e j = i) (hJ : ∀ i ∈ first, i ∉ J)
    (v : Grid d) (F : ℕ) (hf : ∀ x : Grid d, visible first J x = v →
      (B.filter fun p => short first p.1 = short first x).card ≤ F) :
    (group first J B v).card ≤ F * (2*(Nat.log 2 (boxSize e B / F) + 1))^m := by
  let L := Fin.cons (α := fun _ : Fin (m+1) => ℕ) (Fintype.card H)
    (fun i => (B.image fun p => p.1 (e i)).card)
  let U := (group first J B v).image (encode e)
  have he' (i : Fin m) := (he _).mpr ⟨i, rfl⟩
  have hL : ∀ z ∈ U, ∀ i, z i < L i := by
    intro z hz i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hk,x,hx,hx'⟩ := unpack (mem_filter.mp hp).1
    cases i using Fin.cases with
    | zero => exact hk
    | succ i =>
      simp only [encode, L, Fin.cons_succ, ← hx', kept hJ (he' i)]
      exact (extent (he' i) hx).2
  have hcard := downset_union_card (F := F) hL
  rw [← card_image_of_injOn (encode_inj (B := B) he hJ v)]
  simp only [L, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.succ_sub_one] at hcard
  apply hcard
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  obtain ⟨hk,x,hx,hx'⟩ := unpack hp
  have hv' : visible first J x = v := by rw [visible, hx', hv]
  refine ⟨(fixed first B (short first x)).image (encode e), ?_,
    card_image_le.trans ((fixed_card _ _ _).trans (hf x hv')), fixed_down he' _⟩
  refine mem_image.mpr ⟨(p.1, x), mem_fixed.mpr ⟨hk,hx,rfl⟩, ?_⟩
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [encode, ← hx', kept hJ (he' i)]

variable {τ Λ : Type} {T : Finset τ} {f : τ → ℕ} {R b : ℕ}

/-- At a fixed window the same piece can have several active lifts. Each
one contributes the parameter points in its intersection with the window. -/
structure Lifts (τ Λ H : Type) (d : ℕ) where
  active : τ → Finset Λ
  points : τ → Λ → Finset (Grid d × H)

def permitted (W : Lifts τ Λ H d) (first : List (Fin d)) (J : Finset (Fin d))
    (t : τ) (l : Λ) :=
  (W.points t l).image fun p => visible first J p.1

/-- Each lift has at most `f t` points for fixed short coordinates, and
meets at most `b` visible tuples. The common ratio `R` controls the size
of the long rectangle relative to the largest fibre in each active piece. -/
structure Data (first : List (Fin d)) (J : Finset (Fin d)) (e : Fin m ↪ Fin d)
    (T : Finset τ) (f : τ → ℕ) (b R : ℕ) (B : Finset (Grid d × H))
    (W : Lifts τ Λ H d) : Prop where
  cover : ∀ p ∈ B, ∃ t ∈ T, ∃ l ∈ W.active t, p ∈ W.points t l
  local_card : ∀ t ∈ T, ∀ l ∈ W.active t, ∀ s : Grid d,
    ((W.points t l).filter fun p => short first p.1 = s).card ≤ f t
  width : ∀ t ∈ T, ∀ l ∈ W.active t, (permitted W first J t l).card ≤ b
  ratio : ∀ t ∈ T, (W.active t).Nonempty → boxSize e B ≤ R * f t

variable {W : Lifts τ Λ H d}

private def budget (first : List (Fin d)) (J : Finset (Fin d)) (T : Finset τ)
    (f : τ → ℕ) (W : Lifts τ Λ H d) (v : Grid d) :=
  ∑ t ∈ T, ∑ l ∈ W.active t, if v ∈ permitted W first J t l then f t else 0

private lemma raw (h : Data first J e T f b R B W) (x : Grid d) :
    (B.filter fun p => short first p.1 = short first x).card ≤
      budget first J T f W (visible first J x) := by
  let S := fun t l => (W.points t l).filter fun p => short first p.1 = short first x
  have hs : (B.filter fun p => short first p.1 = short first x) ⊆
      T.biUnion (fun t => (W.active t).biUnion (S t)) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨t,ht,l,hl,hm⟩ := h.cover p hp
    exact mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hm,he⟩⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro t ht
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro l hl
  split
  · exact h.local_card t ht l hl _
  · next hn =>
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact hn (mem_image.mpr ⟨p,hp,same_short he⟩)

private lemma budget_ratio (h : Data first J e T f b R B W) (v : Grid d) :
    boxSize e B / budget first J T f W v ≤ R := by
  let g := fun t l => if v ∈ permitted W first J t l then f t else 0
  by_cases hp : ∃ t ∈ T, ∃ l ∈ W.active t, v ∈ permitted W first J t l
  · obtain ⟨t, ht, l, hl, hv⟩ := hp
    have hle : f t ≤ budget first J T f W v := by
      have he : f t = g t l := by simp [g,hv]
      exact he.le.trans ((single_le_sum (f := g t) (fun _ _ => Nat.zero_le _) hl).trans
        (single_le_sum (f := fun i => ∑ j ∈ W.active i, g i j) (fun _ _ => Nat.zero_le _) ht))
    have hc := (h.ratio t ht ⟨l, hl⟩).trans (Nat.mul_le_mul_left _ hle)
    by_cases hz : budget first J T f W v = 0
    · simp [hz]
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hc)
  · push Not at hp
    have he : budget first J T f W v = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun l hl => if_neg (hp t ht l hl)
    simp [he]

private lemma sum_budget (h : Data first J e T f b R B W) (V : Finset (Grid d)) :
    (∑ v ∈ V, budget first J T f W v) ≤ b * ∑ t ∈ T, (W.active t).card * f t := by
  unfold budget
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro t ht
  rw [sum_comm, mul_left_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro l hl
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (card_le_card (show V.filter (fun v => v ∈ permitted W first J t l) ⊆
    permitted W first J t l from fun _ hv => (mem_filter.mp hv).2)).trans (h.width t ht l hl)

/-- Estimate at one window. The bound has one factor for each long
coordinate. There is no additional factor for the height coordinate. -/
theorem projected_fibre (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hJ : ∀ i ∈ first, i ∉ J) (h : Data first J e T f b R B W) :
    projectedCount first J B ≤
      (2*(Nat.log 2 R + 1))^m * b * ∑ t ∈ T, (W.active t).card * f t := by
  let V := (projected first J B).image (fun p => short first p.2)
  let factor := (2*(Nat.log 2 R + 1))^m
  have hm : Set.MapsTo (fun p : ℕ × Grid d => short first p.2)
      (projected first J B) V := by
    intro p hp
    change short first p.2 ∈ V
    exact mem_image.mpr ⟨p,hp,rfl⟩
  have hproj : projectedCount first J B = (projected first J B).card :=
    (card_stack (Fintype.card H) (fun k => (run first (level B k)).image (project Jᶜ))).symm
  rw [hproj, card_eq_sum_card_fiberwise hm, mul_assoc]
  refine le_trans (b := factor * ∑ v ∈ V, budget first J T f W v) ?_
    (Nat.mul_le_mul_left _ (sum_budget h V))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have hf : ∀ x, visible first J x = v →
      (B.filter fun p => short first p.1 = short first x).card ≤ budget first J T f W v :=
    fun x hx => by rw [← hx]; exact raw h x
  rw [mul_comm factor]
  refine (group_card he hJ v _ hf).trans (Nat.mul_le_mul_left _ ?_)
  unfold factor
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.log_mono_right (budget_ratio h v)) 1)) _

variable {Ω : Type} {U : Finset Ω} {μ : Ω → ℝ} {M : ℝ}

/-- Sum over a finite partition of window positions and cosets. The
integral of the number of active lifts of any one piece is at most `M`.
Only the sum of the individual fibre bounds remains. -/
theorem integrated_fibre (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hJ : ∀ i ∈ first, i ∉ J) (hμ : ∀ u ∈ U, 0 ≤ μ u)
    {B : Ω → Finset (Grid d × H)} {W : Ω → Lifts τ Λ H d}
    (h : ∀ u ∈ U, Data first J e T f b R (B u) (W u))
    (hM : ∀ t ∈ T, ∑ u ∈ U, μ u * ((W u).active t).card ≤ M) :
    ∑ u ∈ U, μ u * projectedCount first J (B u) ≤
      ((↑((2*(Nat.log 2 R + 1))^m * b) : ℝ) * M) * ∑ t ∈ T, (f t : ℝ) := by
  let c := (2*(Nat.log 2 R + 1))^m * b
  calc
    _ ≤ ∑ u ∈ U, μ u * (c * (∑ t ∈ T, ((W u).active t).card * f t) : ℕ) := by
      exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (projected_fibre he hJ (h u hu))) (hμ u hu)
    _ = (c : ℝ) * ∑ t ∈ T, (∑ u ∈ U, μ u * ((W u).active t).card) * f t := by
      simp only [Nat.cast_mul, Nat.cast_sum, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (c : ℝ) * (M * ∑ t ∈ T, (f t : ℝ)) := by
      rw [mul_sum _ _ M]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hM t ht) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Pass from the marked projection count and one chosen fibre in each
piece to the first-list mass estimate. The cost hypothesis is purely
numerical. The number `α` is the normalized lower threshold for marking. -/
theorem axis_mass_of_lifts {G : Type} [AddCommGroup G] {A T : Finset G} {q : ℕ}
    {w z δ α : ℝ} (ha : A.Nonempty) (F : Frame G d) (I : Finset (Fin d))
    (hq : I.card = q) (hw : Real.log ((∏ i ∈ I, (2*F.l i+1) : ℕ) : ℝ) = w)
    (chosen : G → Finset G) (param : G → Grid d)
    (hsub : ∀ t ∈ T, chosen t ⊆ A)
    (hd : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (chosen t) (chosen t'))
    (hf : ∀ t ∈ T, ∀ x ∈ chosen t, ∃ y ∈ F.H, ∃ u : Grid d,
      (∀ i, (u i).natAbs ≤ F.l i) ∧ (∀ i ∈ I, u i = param t i) ∧ x = t + (y + F.φ u))
    (he : ∀ i, i ∈ first ↔ ∃ j, e j = i)
    (hJ : ∀ i ∈ first, i ∉ J) (hμ : ∀ u ∈ U, 0 ≤ μ u)
    {B : Ω → Finset (Grid d × H)} {W : Ω → Lifts G Λ H d}
    (h : ∀ u ∈ U, Data first J e T (fun t => (chosen t).card) b R (B u) (W u))
    (hM : ∀ t ∈ T, ∑ u ∈ U, μ u * ((W u).active t).card ≤ M)
    (hα : 0 < α) (hmark : α * A.card ≤ ∑ u ∈ U, μ u * projectedCount first J (B u))
    (hcost : (↑((2*(Nat.log 2 R + 1))^m * b) : ℝ) * M ≤ α * Real.exp (w-z+δ)) :
    AxisMass A T (F.box F.l) d q w z δ := by
  let X := T.biUnion chosen
  have hcard : X.card = ∑ t ∈ T, (chosen t).card :=
    card_biUnion (fun _ ht _ ht' hne => hd _ ht _ ht' hne)
  have hcnt : (A.card:ℝ) ≤ Real.exp (w-z+δ) * X.card := by
    apply le_of_mul_le_mul_left _ hα
    rw [← mul_assoc, hcard, Nat.cast_sum]
    exact (hmark.trans (integrated_fibre he hJ hμ h hM)).trans
      (mul_le_mul_of_nonneg_right hcost (sum_nonneg fun t _ => Nat.cast_nonneg _))
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hx : 0 < (X.card:ℝ) := pos_of_mul_pos_right (hp.trans_le hcnt) (Real.exp_pos _).le
  refine ⟨F, I, X, rfl, hq, hw, card_pos.mp (by exact_mod_cast hx), ?_, ⟨param, ?_⟩, ?_⟩
  · intro x hX
    obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hX
    exact hsub t ht hx
  · intro x hX
    obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hX
    exact ⟨t,ht,hf t ht x hx⟩
  · have hl := Real.log_le_log hp hcnt
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at hl
    exact sub_le_iff_le_add.mpr hl

end Bukh.Rank.FibreBound
