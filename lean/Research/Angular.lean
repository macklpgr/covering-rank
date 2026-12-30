import Research.Layers
import Mathlib.Data.ZMod.Basic

/-!
Expansion on an equal mesh of half-open cells. A sum of two unit cells
includes each coordinate carry in `{0,1}`. We first obtain the full
Euclidean factor by a finite subdivision, then cut the circle coordinates
to half of their period. A union and intersection argument proves that
circle compression contracts the sum, including for composite periods.
No downward closure is required on the real axes.
-/
noncomputable section
namespace Bukh.Rank.Angular

open Finset Compression Real
open scoped Pointwise Classical

variable {d n : ℕ} {P Q : Finset (Grid d)}

/-- Digits of a point in an equal subdivision of a unit cell. -/
def cube (d n : ℕ) : Finset (Grid d) := Fintype.piFinset (fun _ => Ico 0 (n : ℤ))

lemma mem_cube {x : Grid d} : x ∈ cube d n ↔ ∀ i, 0 ≤ x i ∧ x i < n := by
  simp only [cube, Fintype.mem_piFinset, mem_Ico]

private lemma cube_card (d n : ℕ) : (cube d n).card = n ^ d := by
  simp [cube, Fintype.card_piFinset, Int.card_Ico]

private def subdivide (n : ℕ) (P : Finset (Grid d)) :=
  (P ×ˢ cube d n).image fun p => n • p.1 + p.2

private lemma subdivide_card (hn : 0 < n) (P : Finset (Grid d)) :
    (subdivide n P).card = P.card * n^d := by
  unfold subdivide
  rw [card_image_iff.mpr, card_product, cube_card]
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
  have ha := mem_cube.mp (mem_product.mp hx).2
  have hb := mem_cube.mp (mem_product.mp hy).2
  change n • x + a = n • y + b at he
  have hxy : x = y := by
    ext i
    have h := congrArg (fun z : ℤ => z / n) (congrFun he i)
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h
    rw [Int.mul_add_ediv_left _ _ (by omega), Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (ha i).1 (ha i).2, Int.ediv_eq_zero_of_lt (hb i).1 (hb i).2] at h
    exact add_right_cancel h
  subst y
  exact Prod.ext rfl (add_left_cancel he)

/-- Carries from a finer subdivision stay inside the coarse sum of cells. -/
private lemma subdivide_sum (n : ℕ) (P Q : Finset (Grid d)) :
    subdivide n P + subdivide n Q ⊆ subdivide n (P + Q + cube d 2) := by
  intro z hz
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hz
  obtain ⟨⟨x,a⟩,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨⟨y,b⟩,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,ha⟩ := mem_product.mp hx
  obtain ⟨hy,hb⟩ := mem_product.mp hy
  let c : Grid d := fun i => if a i + b i < n then 0 else 1
  have hc : c ∈ cube d 2 := by
    rw [mem_cube]
    intro i
    unfold c
    split <;> norm_num
  have hr : a + b - n • c ∈ cube d n := by
    rw [mem_cube]
    intro i
    have h₁ : 0 ≤ a i ∧ a i < n := mem_cube.mp ha i
    have h₂ : 0 ≤ b i ∧ b i < n := mem_cube.mp hb i
    simp only [Pi.sub_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, c]
    split <;> simp only [mul_zero, mul_one] <;> omega
  refine mem_image.mpr ⟨(x+y+c, a+b-n • c),
    mem_product.mpr ⟨add_mem_add (add_mem_add hx hy) hc, hr⟩, ?_⟩
  change n • (x+y+c) + (a+b-n • c) = n • x + a + (n • y + b)
  rw [smul_add, smul_add, add_assoc, add_sub_cancel, add_add_add_comm]

/-- A projected subdivision loses a full factor of `n` on any deleted axis. -/
private lemma projection_card (n : ℕ) (P : Finset (Grid d)) (i : Fin d) :
    n * ((subdivide n P).image (project {i}ᶜ)).card ≤ P.card * n^d := by
  let S := Fintype.piFinset (fun j : Fin d => Ico (0:ℤ) (if j = i then 1 else n))
  have hS : n * S.card = n^d := by
    let f := fun j : Fin d => (Ico (0:ℤ) (if j = i then 1 else n)).card
    rw [Fintype.card_piFinset, ← prod_erase_mul _ f (mem_univ i),
      show f i = 1 by simp [f, Int.card_Ico], mul_one]
    have he : ∏ j ∈ univ.erase i, f j = ∏ _j ∈ univ.erase i, n :=
      prod_congr rfl (fun j hj => by simp [f, (mem_erase.mp hj).1, Int.card_Ico])
    rw [he, mul_prod_erase _ (fun _ => n) (mem_univ i)]
    simp
  have hsub : (subdivide n P).image (project {i}ᶜ) ⊆
      (P ×ˢ S).image (fun p => project {i}ᶜ (n • p.1 + p.2)) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨x,a⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,ha⟩ := mem_product.mp h
    refine mem_image.mpr ⟨(x,Function.update a i 0), mem_product.mpr ⟨hx,?_⟩, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using mem_cube.mp ha j
    · ext j
      by_cases hj : j = i <;> simp [project,hj]
  apply (Nat.mul_le_mul_left n ((card_le_card hsub).trans card_image_le)).trans
  rw [card_product, mul_left_comm, hS]

private lemma boundary (hn : 0 < n) {axes : List (Fin d)} (ha : ∀ i, i ∈ axes)
    (P : Finset (Grid d)) :
    n * (2^d * P.card) * n^d ≤ n * weight (run axes (subdivide n P)) +
      d * (2^d * P.card) * n^d := by
  let A := run axes (subdivide n P)
  have hA : A.card = P.card * n^d := (card_run _ _).trans (subdivide_card hn P)
  have hd := down_run ha (subdivide n P)
  let D := fun i : Fin d => A.filter fun x => ({i} : Finset (Fin d)) ⊆ zeros x
  have hi (i : Fin d) : n * (D i).card ≤ P.card * n^d := by
    unfold D A
    rw [← project_zero hd]
    exact (Nat.mul_le_mul_left _ (project_run _ _ _)).trans (projection_card n P i)
  let good := fun x : Grid d => ∀ i, 0 < x i
  have hbad : n * (A.filter fun x => ¬ good x).card ≤ d * (P.card * n^d) := by
    have hs : (A.filter fun x => ¬ good x) ⊆ univ.biUnion D := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨i,hi'⟩ := not_forall.mp h
      have hz : x i = 0 := le_antisymm (not_lt.mp hi') ((hd _ hx).1 i)
      exact mem_biUnion.mpr ⟨i, mem_univ _,mem_filter.mpr ⟨hx,by simp [zeros,hz]⟩⟩
    apply (Nat.mul_le_mul_left n ((card_le_card hs).trans card_biUnion_le)).trans
    rw [mul_sum]
    simpa using (sum_le_sum (s := univ) fun i _ => hi i)
  have hw : 2^d * (A.filter good).card ≤ weight A := by
    let term : Grid d → ℕ := fun x => 2 ^ (univ.filter fun i => 0 < x i).card
    have hw' : ∑ x ∈ A.filter good, term x = (A.filter good).card * 2^d := by
      apply sum_const_nat
      intro x hx
      have h := (mem_filter.mp hx).2
      simp [term, show (∀ i, 0 < x i) from h]
    rw [mul_comm, ← hw']
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have h := card_filter_add_card_filter_not (s := A) good
  calc
    _ = n * (2^d * (A.filter good).card) + 2^d * (n * (A.filter fun x => ¬ good x).card) := by
      rw [show n * (2^d * P.card) * n^d = n * (2^d * (P.card * n^d)) by ring,
        ← hA, ← h]
      ring
    _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hbad)).trans_eq
      (by unfold A; ring)

/-- A sufficiently fine subdivision makes the boundary loss strictly
less than one coarse cell. -/
private lemma recover {axes : List (Fin d)} (ha : ∀ i, i ∈ axes) {N : ℕ}
    (hn : d * (2^d * P.card) < n) (h : weight (run axes (subdivide n P)) ≤ N * n^d) :
    2^d * P.card ≤ N := by
  have hn' : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have hc := (boundary hn' ha P).trans (add_le_add (Nat.mul_le_mul_left _ h) le_rfl)
  rw [← mul_assoc n N, ← add_mul] at hc
  have ht := Nat.le_of_mul_le_mul_right hc (show 0 < n^d by positivity)
  by_contra! he
  have hl := Nat.mul_le_mul_left n (show N+1 ≤ 2^d * P.card from he)
  rw [mul_add,mul_one] at hl
  omega

/-- Equal-mesh Brunn--Minkowski for unions of half-open cells. The carry
cube accounts for every cell reached by the sum. There is no boundary
error and the input sets need not be downsets. -/
theorem cell_sum (P Q : Finset (Grid d)) :
    2^d * min P.card Q.card ≤ (P + Q + cube d 2).card := by
  let n := max (d * (2^d * P.card)) (d * (2^d * Q.card)) + 1
  have hn : 0 < n := Nat.succ_pos _
  let axes := (univ : Finset (Fin d)).toList
  have ha : ∀ i, i ∈ axes := by simp [axes]
  let A := run axes (subdivide n P)
  let B := run axes (subdivide n Q)
  have hs : min (weight A) (weight B) ≤ (A + B).card := by
    have h := weight_sumset (down_run ha (subdivide n P)) (down_run ha (subdivide n Q))
    have hsq : min (weight A) (weight B) ^ 2 ≤ (A + B).card ^ 2 := by
      rw [sq]
      exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans h
    nlinarith
  have h := hs.trans ((run_add_card axes _ _).trans
    ((card_le_card (subdivide_sum n P Q)).trans_eq (subdivide_card hn _)))
  rcases min_le_iff.mp h with h|h
  · exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (recover ha
      (Nat.lt_succ_of_le (le_max_left _ _)) h)
  · exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (recover ha
      (Nat.lt_succ_of_le (le_max_right _ _)) h)

variable {m e b : ℕ} {I J : Finset (Fin d)}

/-- Keep the first half of the period `2 * m` on the circle coordinates. -/
def cut (P : Finset (Grid d)) (I : Finset (Fin d)) (m : ℕ) :=
  P.filter fun x => ∀ i ∈ I, x i < (m : ℤ)

/-- Coordinates outside the initial interval of length `e`. -/
def high (I : Finset (Fin d)) (e : ℕ) (x : Grid d) :=
  I.filter fun i => (e : ℤ) ≤ x i

/-- On one tail, send each omitted point paired with a low digit to the
point with that digit substituted, paired with its original digit. -/
private lemma cut_one {i : Fin d} (he : e ≤ m)
    (h : ∀ x ∈ P, x i < (2*m : ℕ) ∧ ∀ t : ℤ, e ≤ t → t ≤ x i → Function.update x i t ∈ P) :
    ((m : ℝ) - e) * P.card ≤ (2 * (m : ℝ) - e) * (P.filter fun x => x i < (m : ℤ)).card := by
  let A := P.filter fun x => x i < (m : ℤ)
  let B := P.filter fun x => ¬ (x i < (m : ℤ))
  let f := fun p : Grid d × ℤ => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse f f from fun ⟨x,t⟩ => by simp [f])
  have hc : (B ×ˢ Ico (e:ℤ) m).card ≤ (A ×ˢ Ico (m:ℤ) (2*m)).card := by
    refine card_le_card_of_injOn f ?_ hi.injOn
    rintro ⟨x,t⟩ hp
    obtain ⟨hx,ht⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨ht,ht'⟩ := mem_Ico.mp ht
    change ¬ x i < (m : ℤ) at hx'
    change t < m at ht'
    obtain ⟨h₀,h₁⟩ := h x hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨h₁ t ht (by omega), ?_⟩, mem_Ico.mpr ?_⟩
    · simpa [f] using ht'
    · change (m:ℤ) ≤ x i ∧ x i < 2*m
      omega
  rw [card_product, card_product, Int.card_Ico, Int.card_Ico,
    show ((m:ℤ) - e).toNat = m-e by omega, show (2*(m:ℤ) - m).toNat = m by omega] at hc
  have hb : (B.card:ℝ) * ((m:ℝ) - e) ≤ A.card * (m:ℝ) := by
    rw [← Nat.cast_sub he]
    exact_mod_cast hc
  have hcard : (P.card:ℝ) = A.card + (B.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=P) (fun x => x i < (m : ℤ))).symm
  rw [hcard]
  change _ ≤ (2 * (m : ℝ) - e) * A.card
  linarith

/-- On a fixed high-coordinate pattern the coordinate losses multiply
only over the high axes. -/
private lemma cut_many (he : e ≤ m) (hm : 0 < m)
    (h : ∀ i ∈ J, ∀ x ∈ P, x i < (2*m : ℕ) ∧
      ∀ t : ℤ, e ≤ t → t ≤ x i → Function.update x i t ∈ P) :
    (((m:ℝ)-e) / (2*m-e))^J.card * P.card ≤ (cut P J m).card := by
  induction J using Finset.induction_on with
  | empty => simp [cut]
  | @insert i J hi ih =>
    have hp : 0 < 2 * (m:ℝ) - e := by
      have : (e:ℝ) ≤ m := by exact_mod_cast he
      linarith [show (0:ℝ) < m by exact_mod_cast hm]
    have he' : (e:ℝ) ≤ m := by exact_mod_cast he
    have h' := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hi' (x : Grid d) (hx : x ∈ cut P J m) :
        x i < (2*m : ℕ) ∧ ∀ t : ℤ, e ≤ t → t ≤ x i → Function.update x i t ∈ cut P J m := by
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hu,hd⟩ := h i (mem_insert_self _ _) x hx
      refine ⟨hu,fun t ht ht' => mem_filter.mpr ⟨hd t ht ht',?_⟩⟩
      intro j hj
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simpa [hji] using hx' j hj
    have heq : cut P (insert i J) m = (cut P J m).filter fun x => x i < (m : ℤ) := by
      ext x
      simp only [cut, mem_filter, forall_mem_insert]
      tauto
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,heq]
    refine (mul_le_mul_of_nonneg_left h' (div_nonneg (sub_nonneg.mpr he') hp.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ (2 * (m:ℝ) - e)]
    exact cut_one he hi'

/-- Exact lower bound for the retained fraction of cells. -/
theorem cut_card (hD : ∀ i ∈ I, DownAt i P) (hP : ∀ x ∈ P, ∀ i ∈ I, x i < (2*m : ℕ))
    (hb : ∀ x ∈ P, (high I e x).card ≤ b) (he : e ≤ m) (hm : 0 < m) :
    (((m:ℝ)-e) / (2*m-e))^b * P.card ≤ (cut P I m).card := by
  let α := ((m:ℝ)-e) / (2*m-e)
  have he' : (e:ℝ) ≤ m := by exact_mod_cast he
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα' : α ≤ 1 := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    exact (div_le_one (by linarith : 0 < 2*(m:ℝ)-e)).mpr (by linarith)
  let U := fun J => P.filter fun x => high I e x = J
  have hJ (J : Finset (Fin d)) :
      α^b * (U J).card ≤ ((cut P I m).filter fun x => high I e x = J).card := by
    rcases (U J).eq_empty_or_nonempty with hu | ⟨p,hp⟩
    · rw [hu, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hj : J.card ≤ b := hp' ▸ hb p hp
    have hh (i : Fin d) (hi : i ∈ J) (x : Grid d) (hx : x ∈ U J) :
        x i < (2*m : ℕ) ∧ ∀ t : ℤ, e ≤ t → t ≤ x i → Function.update x i t ∈ U J := by
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hi' : i ∈ high I e x := hx'.symm ▸ hi
      obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi'
      refine ⟨hP x hx i hi₀, fun t ht ht' => mem_filter.mpr
        ⟨(hD i hi₀ x hx).2 t (by omega) ht', ?_⟩⟩
      rw [← hx']
      ext j
      by_cases hji : j = i
      · subst j
        simp [high,ht,hi₁]
      · simp [high,hji]
    have hsub : cut (U J) J m ⊆ (cut P I m).filter fun x => high I e x = J := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hx,hxJ⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hxJ⟩
      intro i hi
      by_cases hxi : (e:ℤ) ≤ x i
      · exact hx' i (hxJ ▸ mem_filter.mpr ⟨hi,hxi⟩)
      · omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα hα' hj)
      (Nat.cast_nonneg _)).trans ((cut_many he hm hh).trans (Nat.cast_le.mpr (card_le_card hsub)))
  have total (X : Finset (Grid d)) :
      (X.card:ℝ) = ∑ J, ((X.filter fun x => high I e x = J).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise
      (s:=X) (t:=univ) (f:=high I e) (fun _ _ => mem_univ _)
  rw [total P,total (cut P I m),mul_sum]
  exact sum_le_sum fun J _ => hJ J

/-- Circle coordinates are reduced modulo the period. Real coordinates
are left unchanged. -/
def wrap (I : Finset (Fin d)) (m : ℕ) (x : Grid d) : Grid d :=
  fun i => if i ∈ I then x i % (2*(m:ℤ)) else x i

/-- Indices of half-open output cells reached by adding the input cells.
The extra cube represents the fractional parts adding across a boundary. -/
def circleSum (I : Finset (Fin d)) (m : ℕ) (P Q : Finset (Grid d)) :=
  (P + Q + cube d 2).image (wrap I m)

theorem no_wrap (hP : ∀ i ∈ I, DownAt i P) (hQ : ∀ i ∈ I, DownAt i Q) :
    cut P I m + cut Q I m + cube d 2 ⊆ circleSum I m P Q := by
  intro w hw
  obtain ⟨z,hz,a,ha,rfl⟩ := mem_add.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine mem_image.mpr ⟨_, add_mem_add (add_mem_add hx hy) ha, ?_⟩
  ext i
  unfold wrap
  split
  · next hi =>
      have := (hP i hi x hx).1
      have := (hQ i hi y hy).1
      have := hx' i hi
      have := hy' i hi
      have := mem_cube.mp ha i
      simp only [Pi.add_apply]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · rfl

private lemma retention {η : ℝ} (hm : 0 < m)
    (hη : (e:ℝ) ≤ 2*m*η) (hη' : η ≤ 1/4) :
    e ≤ m ∧ exp (-(4*η)) / 2 ≤ ((m:ℝ) - e)/(2*m-e) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (e:ℝ) ≤ m := by nlinarith
  have hη₀ : 0 ≤ η := by
    by_contra! h
    have : 2*(m:ℝ)*η < 0 := by exact mul_neg_of_pos_of_neg (by positivity) h
    exact (not_lt.mpr (Nat.cast_nonneg e)) (hη.trans_lt this)
  refine ⟨by exact_mod_cast he, ?_⟩
  have h₁ : exp (-(4*η)) ≤ 1 - 2*η := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (4*η))
      (by linarith : 0 ≤ 1 - 2*η)
    nlinarith only [ht,hη₀,hη']
  calc
    _ ≤ (1 - 2*η)/2 := by gcongr
    _ ≤ ((m:ℝ)-e)/(2*m) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by linarith) (by simp)

/-- Expansion on the discrete cylinder of half-open cells. There are
`d` axes in total and `I.card` circular ones of period `2*m`. Each input
is downwards closed only in the circle coordinates. At most `b` of these
coordinates may lie at or above threshold `e`, whose mesh fraction is at
most `η`. The factor is independent of the subdivision size. -/
theorem angular_sum {η : ℝ} (hm : 0 < m)
    (hη : (e:ℝ) ≤ 2*m*η) (hη' : η ≤ 1/4) (hb : b ≤ I.card)
    (hp : ∀ i ∈ I, DownAt i P) (hq : ∀ i ∈ I, DownAt i Q)
    (hP : ∀ x ∈ P, ∀ i ∈ I, x i < (2*m : ℕ))
    (hQ : ∀ y ∈ Q, ∀ i ∈ I, y i < (2*m : ℕ))
    (hbp : ∀ x ∈ P, (high I e x).card ≤ b) (hbq : ∀ y ∈ Q, (high I e y).card ≤ b) :
    (2:ℝ)^(d-b) * exp (-(4*I.card*η)) * min (P.card:ℝ) Q.card ≤ (circleSum I m P Q).card := by
  obtain ⟨he,hα⟩ := retention hm hη hη'
  have hcut : (exp (-(4*η))/2)^b * min (P.card:ℝ) Q.card ≤
      min ((cut P I m).card:ℝ) (cut Q I m).card := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    have hpow := pow_le_pow_left₀ (by positivity) hα b
    exact min_le_min
      ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (cut_card hp hP hbp he hm))
      ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (cut_card hq hQ hbq he hm))
  have hbd : b ≤ d := hb.trans (by simpa using card_le_univ I)
  have hη₀ : 0 ≤ η := by
    by_contra! h
    have : 2*(m:ℝ)*η < 0 := mul_neg_of_pos_of_neg (by positivity) h
    exact (not_lt.mpr (Nat.cast_nonneg e)) (hη.trans_lt this)
  have hl : exp (-(4*I.card*η)) ≤ exp (-(4*η)) ^ b := by
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ I.card by exact_mod_cast hb) hη₀]
  calc
    _ ≤ (2:ℝ)^(d-b) * exp (-(4*η)) ^ b * min (P.card:ℝ) Q.card := by gcongr
    _ = (2:ℝ)^d * ((exp (-(4*η))/2)^b * min (P.card:ℝ) Q.card) := by
      rw [div_pow, pow_sub₀ _ (by norm_num) hbd]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcut (by positivity : (0:ℝ) ≤ 2^d)).trans (by
      exact_mod_cast (cell_sum (cut P I m) (cut Q I m)).trans (card_le_card (no_wrap hp hq)))

section Circle

/-- The carry gives the one-dimensional circle inequality for every
period. If a nonempty proper overlap exists with a shifted second set,
replace the pair by their union and intersection. Otherwise one point at
the edge of the first set produces a full translated copy of the second
outside the old sum. -/
theorem cyclic_carry {p : ℕ} [NeZero p] (A B : Finset (ZMod p))
    (ha : A.Nonempty) (hb : B.Nonempty) :
    min p (A.card + B.card) ≤ (A + B + {0,1}).card := by
  induction hn : B.card using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases h : ∃ d : ZMod p, (A ∩ (B + {d})).Nonempty ∧ ¬ B + {d} ⊆ A
    · obtain ⟨d,hd,hsub⟩ := h
      let D := B + {d}
      have he : D.card = B.card := card_add_singleton _ _
      have hlt : (A ∩ D).card < n := by
        rw [← hn, ← he]
        exact card_lt_card ⟨inter_subset_right,fun hu => hsub (hu.trans inter_subset_left)⟩
      have hs := ih _ hlt (A ∪ D) (A ∩ D) (ha.mono subset_union_left) hd rfl
      rw [card_union_add_card_inter, he, hn] at hs
      have hsum : (A ∪ D) + (A ∩ D) ⊆ A + D := by
        rw [union_add]
        refine union_subset (add_subset_add_left inter_subset_right) ?_
        rw [add_comm]
        exact add_subset_add_right inter_subset_left
      refine hs.trans ((card_le_card (add_subset_add_right (t := {0,1}) hsum)).trans_eq ?_)
      unfold D
      rw [← add_assoc,add_right_comm _ ({d} : Finset (ZMod p)),card_add_singleton]
    · obtain ⟨b,hb'⟩ := hb
      have hs : A + {b} ⊆ A + B + {0,1} := by
        intro z hz
        have hz' : z ∈ A + B := add_subset_add_left (singleton_subset_iff.mpr hb') hz
        exact mem_add.mpr ⟨z,hz',0,by simp,add_zero z⟩
      by_cases hfull : A = univ
      · apply (min_le_left _ _).trans
        exact le_trans (by rw [card_add_singleton,hfull,card_univ,ZMod.card]) (card_le_card hs)
      have hex : ∃ y ∈ A, y + 1 ∉ A := by
        by_contra! hc
        obtain ⟨x,hx⟩ := ha
        have hmem (i : ℕ) : x + i ∈ A := by
          induction i with
          | zero => simpa
          | succ i hi => simpa [← add_assoc] using hc _ hi
        apply hfull
        apply eq_univ_of_forall
        intro y
        simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hmem (y-x).val
      obtain ⟨y,hy,hy'⟩ := hex
      have hd : Disjoint (A + {b}) ({y+1} + B) := by
        apply disjoint_left.mpr
        intro z hz hz'
        obtain ⟨a, haa,u, hu,rfl⟩ := mem_add.mp hz
        obtain rfl := mem_singleton.mp hu
        obtain ⟨v,hv,w,hw,he⟩ := mem_add.mp hz'
        obtain rfl := mem_singleton.mp hv
        let d := y + 1 - u
        have hev : w + d = a := by
          unfold d
          rw [← add_sub_assoc, add_comm w, he, add_sub_cancel_right]
        have hwt : w + d ∈ B + {d} := add_mem_add hw (mem_singleton_self _)
        have hsub : B + {d} ⊆ A :=
          by_contra (fun hh => h ⟨d, ⟨a, mem_inter.mpr ⟨haa, hev ▸ hwt⟩⟩, hh⟩)
        exact hy' (by simpa [d] using hsub (add_mem_add hb' (mem_singleton_self d)))
      have hsub : A + {b} ∪ ({y+1}+B) ⊆ A + B + {0,1} := by
        refine union_subset hs ?_
        intro z hz
        obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hz
        obtain rfl := mem_singleton.mp hv
        exact mem_add.mpr ⟨y+w,add_mem_add hy hw,1,by simp,add_right_comm y w 1⟩
      have hl := card_le_card hsub
      rw [card_union_of_disjoint hd,card_add_singleton,card_singleton_add,hn] at hl
      exact (min_le_right _ _).trans hl

private lemma line_bound {p : ℕ} [NeZero p] {A B C : Finset ℤ}
    (ha : A.Nonempty) (hb : B.Nonempty)
    (ha' : ∀ a ∈ A, 0 ≤ a ∧ a < (p:ℤ)) (hb' : ∀ b ∈ B, 0 ≤ b ∧ b < (p:ℤ))
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c : ℤ, 0 ≤ c → c < 2 → (a+b+c) % p ∈ C) :
    min p (A.card + B.card) ≤ C.card := by
  let f := fun x : ℤ => (x : ZMod p)
  have he {S : Finset ℤ} (hs : ∀ a ∈ S, 0 ≤ a ∧ a < (p:ℤ)) : (S.image f).card = S.card := by
    apply card_image_iff.mpr
    intro a ha b hb hab
    have h' := congrArg (fun x : ZMod p => (x.val : ℤ)) hab
    unfold f at h'
    rw [ZMod.val_intCast,ZMod.val_intCast,Int.emod_eq_of_lt (hs a ha).1 (hs a ha).2,
      Int.emod_eq_of_lt (hs b hb).1 (hs b hb).2] at h'
    exact h'
  have hs := cyclic_carry _ _ (ha.image f) (hb.image f)
  rw [he ha', he hb'] at hs
  have hsub : A.image f + B.image f + {0,1} ⊆ C.image f := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hc : ∃ c : ℤ, 0 ≤ c ∧ c < 2 ∧ v = c := by
      rcases mem_insert.mp hv with rfl|hv
      · exact ⟨0,by norm_num⟩
      · exact ⟨1, by norm_num [mem_singleton.mp hv]⟩
    obtain ⟨c,hc₀,hc₁,rfl⟩ := hc
    refine mem_image.mpr ⟨_, h a ha b hb c hc₀ hc₁, ?_⟩
    unfold f
    rw [← ZMod.val_intCast, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_add]
  exact hs.trans ((card_le_card hsub).trans card_image_le)

def InPeriod (I : Finset (Fin d)) (m : ℕ) (P : Finset (Grid d)) : Prop :=
  ∀ x ∈ P, ∀ i ∈ I, 0 ≤ x i ∧ x i < (2*m : ℕ)

private lemma line_period {i : Fin d} (hp : InPeriod I m P) (hi : i ∈ I) (x : Grid d) :
    ∀ a ∈ line i P x, 0 ≤ a ∧ a < (↑(2*m : ℕ):ℤ) := by
  intro a ha
  simpa only [Function.update_self] using hp _ (mem_line.mp ha) i hi

private lemma period_compress {i : Fin d} (hp : InPeriod I m P) (hi : i ∈ I) :
    InPeriod I m (compress i P) := by
  intro x hx j hj
  obtain ⟨hx₀,hx'⟩ := mem_compress.mp hx
  by_cases hji : j = i
  · subst j
    have hsub : line i P x ⊆ Ico (0:ℤ) (2*m) := by
      intro a ha
      exact mem_Ico.mpr (by simpa using line_period hp hi x a ha)
    have h := card_le_card hsub
    rw [Int.card_Ico] at h
    exact ⟨hx₀, by omega⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (line i P x).card by omega)
    simpa only [Function.update_of_ne hji] using hp _ (mem_line.mp ha) j hj

/-- Simultaneously compressing a circular coordinate does not increase the
number of output cells, even with wrap-around and composite period. -/
theorem compress_sum {i : Fin d} (hm : 0 < m) (hi : i ∈ I)
    (hp : InPeriod I m P) (hq : InPeriod I m Q) :
    circleSum I m (compress i P) (compress i Q) ⊆ compress i (circleSum I m P Q) := by
  let : NeZero (2*m) := ⟨by omega⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨v,hv,t,ht,rfl⟩ := mem_add.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
  obtain ⟨hx₀,hx'⟩ := mem_compress.mp hx
  obtain ⟨hy₀,hy'⟩ := mem_compress.mp hy
  let A := line i P x
  let B := line i Q y
  let C := line i (circleSum I m P Q) (wrap I m (x+y+t))
  have hs : min (2*m) (A.card+B.card) ≤ C.card := by
    apply line_bound (card_pos.mp (show 0 < (line i P x).card by omega))
      (card_pos.mp (show 0 < (line i Q y).card by omega))
      (line_period hp hi x) (line_period hq hi y)
    intro a ha b hb c hc hc'
    have ht' : Function.update t i c ∈ cube d 2 := by
      apply mem_cube.mpr
      intro j
      by_cases hj : j = i
      · simp [hj,hc,hc']
      · simpa [hj] using mem_cube.mp ht j
    apply mem_line.mpr
    refine mem_image.mpr ⟨_,add_mem_add (add_mem_add (mem_line.mp ha) (mem_line.mp hb)) ht',?_⟩
    ext j
    by_cases hj : j = i
    · simp [wrap,hj,hi]
    · simp [wrap,Function.update_of_ne hj]
  have ht' := mem_cube.mp ht i
  have hle : (x i + y i + t i) % (2*m : ℤ) ≤ x i + y i + t i :=
    by
      rcases lt_or_ge (x i + y i + t i) (2*m : ℤ) with h|h
      · rw [Int.emod_eq_of_lt (by omega) h]
      · exact (Int.emod_lt_of_pos _ (by omega)).le.trans h
  have hlt := Int.emod_lt_of_pos (x i + y i + t i) (show (0:ℤ) < 2*m by omega)
  rw [mem_compress]
  change _ ∧ _ < (C.card:ℤ)
  simp only [wrap, if_pos hi, Pi.add_apply]
  unfold A B at hs
  exact ⟨Int.emod_nonneg _ (by omega), by omega⟩

private lemma period_run {axes : List (Fin d)} (h : ∀ i ∈ axes, i ∈ I) (hp : InPeriod I m P) :
    InPeriod I m (run axes P) := by
  induction axes generalizing P with
  | nil => exact hp
  | cons i l ih =>
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (period_compress hp (h i (List.mem_cons_self ..)))

theorem circleSum_run {axes : List (Fin d)} (h : ∀ i ∈ axes, i ∈ I)
    (hm : 0 < m) (hp : InPeriod I m P) (hq : InPeriod I m Q) :
    (circleSum I m (run axes P) (run axes Q)).card ≤ (circleSum I m P Q).card := by
  induction axes generalizing P Q with
  | nil => exact le_rfl
  | cons i l ih =>
    have hi := h i (List.mem_cons_self ..)
    apply (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (period_compress hp hi) (period_compress hq hi)).trans
    exact (card_le_card (compress_sum hm hi hp hq)).trans_eq (card_compress _ _)

/-- Equal-mesh angular expansion, including the circular compressions.
The cap on high coordinates applies to the compressed sets, whereas the
conclusion counts the sum of the original cells. -/
theorem angular_torus {axes : List (Fin d)} (ha : ∀ i, i ∈ axes ↔ i ∈ I)
    {η : ℝ} (hm : 0 < m) (hη : (e:ℝ) ≤ 2*m*η) (hη' : η ≤ 1/4) (hb : b ≤ I.card)
    (hp : InPeriod I m P) (hq : InPeriod I m Q)
    (hbp : ∀ x ∈ run axes P, (high I e x).card ≤ b)
    (hbq : ∀ y ∈ run axes Q, (high I e y).card ≤ b) :
    (2:ℝ)^(d-b) * exp (-(4*I.card*η)) * min (P.card:ℝ) Q.card ≤ (circleSum I m P Q).card := by
  have h : ∀ i ∈ axes, i ∈ I := fun i => (ha i).mp
  have h' (A : Finset (Grid d)) (i : Fin d) (hi : i ∈ I) : DownAt i (run axes A) :=
    DownAt.run axes (Or.inl ((ha i).mpr hi))
  have H := angular_sum hm hη hη' hb (h' P) (h' Q)
    (fun x hx i hi => (period_run h hp x hx i hi).2)
    (fun y hy i hi => (period_run h hq y hy i hi).2) hbp hbq
  rw [card_run,card_run] at H
  exact H.trans (Nat.cast_le.mpr (circleSum_run h hm hp hq))

end Circle

open Layers

/-- Approximation criterion for weighted layer pairs. For each pair, the
two inputs must have inner approximations in cells of equal mass `w`.
The sum of these cells must fit in the output up to the same tolerance.
The approximations may depend on the pair and on the tolerance. -/
theorem pair_expansion {C ι κ : Type} {J : Finset C} {U : Finset ι} {V : Finset κ}
    {μ : ι → ℝ} {ν : κ → ℝ} {c : ι → C} {W : ι → ℕ} {hit : ι → ι → κ → Prop}
    {axes : List (Fin d)} (ha : ∀ i, i ∈ axes ↔ i ∈ I)
    {η : ℝ} (hη : η ≤ 1/4) (hb : b ≤ I.card)
    (h : ∀ k : ℕ, ∀ a ∈ J, ∀ a' ∈ J,
      let E := layer U c W a k
      let F := layer U c W a' k
      ∀ δ : ℝ, 0 < δ → ∃ (m e : ℕ) (w : ℝ) (P Q : Finset (Grid d)),
        0 < m ∧ (e:ℝ) ≤ 2*m*η ∧ 0 ≤ w ∧ InPeriod I m P ∧ InPeriod I m Q ∧
        (∀ x ∈ run axes P, (high I e x).card ≤ b) ∧
        (∀ y ∈ run axes Q, (high I e y).card ≤ b) ∧
        mass μ E ≤ w * P.card + δ ∧ mass μ F ≤ w * Q.card + δ ∧
        w * (circleSum I m P Q).card ≤ mass ν (sumCells V hit E F) + δ) :
    PairExpansion J U V μ ν c hit W ((2:ℝ)^(d-b) * exp (-(4*I.card*η))) := by
  intro k a ha' a' ha''
  let E := layer U c W a k
  let F := layer U c W a' k
  let L := (2:ℝ)^(d-b) * exp (-(4*I.card*η))
  let Z := mass ν (sumCells V hit E F)
  let X := min (mass μ E) (mass μ F)
  have hL : 0 < L := by unfold L; positivity
  change L * X ≤ Z
  by_contra! hn
  let δ := (L * X - Z) / (2*(L + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨m,e,w,P,Q,hm,he,hw,hp,hq,hbp,hbq,hP,hQ,hZ⟩ := h k a ha' a' ha'' δ hδ
  have hx : X - δ ≤ w * min (P.card:ℝ) Q.card := by
    rw [mul_min_of_nonneg _ _ hw]
    exact le_min (sub_le_iff_le_add.mpr ((min_le_left _ _).trans hP))
      (sub_le_iff_le_add.mpr ((min_le_right _ _).trans hQ))
  have hs : L * (X - δ) ≤ Z + δ := by
    refine (mul_le_mul_of_nonneg_left hx hL.le).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (angular_torus ha hm he hη hb hp hq hbp hbq) hw).trans hZ
  have heq : δ * (2*(L+1)) = L * X - Z := div_mul_cancel₀ _ (by positivity)
  linarith only [hn, hs, heq]

end Bukh.Rank.Angular
