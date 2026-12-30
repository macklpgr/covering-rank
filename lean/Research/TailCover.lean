import Research.Flags

/-! Angular constraints on the tail yield a finite cover in the orthogonal
tail metric. We record the floor of each orthogonal coordinate modulo a
fixed integer. Decoding the last differing floor first bounds the error
from all later coordinates without any hypothesis on the prefix. -/

noncomputable section
namespace Bukh.Rank.Dual

open Finset Module InnerProductSpace
open scoped InnerProductSpace

variable {s r q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (β : Basis (Fin s) ℝ E)

/-- Orthonormal coordinates adapted to the primal flag. -/
def adapted : OrthonormalBasis (Fin s) ℝ E :=
  gramSchmidtOrthonormalBasis (finrank_eq_card_basis (primal β)) (primal β)

private lemma adapted_zero {j i : Fin s} (h : j < i) : ⟪adapted β j, β i⟫_ℝ = 0 := by
  have ho : (adapted β : Fin s → E) = gramSchmidtNormed ℝ (primal β) := by
    funext k
    apply gramSchmidtOrthonormalBasis_apply
    intro he
    have hn := gramSchmidtNormed_unit_length k (primal β).linearIndependent
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  have hs : Submodule.span ℝ (adapted β '' Set.Iio i) ≤ LinearMap.ker (innerₗ E (β i)) := by
    rw [ho, span_gramSchmidtNormed, span_gramSchmidt_Iio]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [innerₗ_apply_apply, real_inner_comm, biorthogonal, if_neg (ne_of_gt hk)]
  rw [real_inner_comm]
  exact LinearMap.mem_ker.mp (hs (Submodule.subset_span ⟨j, h, rfl⟩))

private lemma adapted_sum (z : E) (i : Fin s) :
    ∑ j, ⟪adapted β j, z⟫_ℝ * ⟪adapted β j, β i⟫_ℝ = ⟪z, β i⟫_ℝ := by
  simpa only [sum_inner, real_inner_smul_left] using
    congrArg (fun w => ⟪w, β i⟫_ℝ) ((adapted β).sum_repr' z)

lemma adapted_diagonal (i : Fin s) :
    height (primal β) i * |⟪adapted β i, β i⟫_ℝ| = 1 := by
  have he := adapted_sum β (primal β i) i
  rw [biorthogonal, if_pos rfl, sum_eq_single_of_mem i (mem_univ i)] at he
  · change |⟪adapted β i, primal β i⟫_ℝ| * _ = 1
    rw [← abs_mul, he, abs_one]
  · intro j _ hji
    rcases hji.lt_or_gt with h|h
    · rw [adapted_zero β h, mul_zero]
    · have hz : ⟪adapted β j, primal β i⟫_ℝ = 0 :=
        gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis (primal β)) (primal β) h
      rw [hz, zero_mul]

private lemma adapted_bound {i : Fin s} (z : E)
    (hh : |⟪z, β i⟫_ℝ| ≤ 8 * Real.sqrt r * ‖β i‖)
    (hl : ∀ j, i < j → |⟪adapted β j, z⟫_ℝ| ≤ 1) :
    |⟪adapted β i, z⟫_ℝ| ≤ (8 * Real.sqrt r + s) * (height (primal β) i * ‖β i‖) := by
  let f := fun j => ⟪adapted β j, z⟫_ℝ * ⟪adapted β j, β i⟫_ℝ
  have ht : |∑ j ∈ univ.erase i, f j| ≤ (s : ℝ) * ‖β i‖ := by
    apply (abs_sum_le_sum_abs f _).trans
    calc
      _ ≤ ∑ _j ∈ univ.erase i, ‖β i‖ := by
        refine sum_le_sum fun j hj => ?_
        unfold f
        rcases (mem_erase.mp hj).1.lt_or_gt with h|h
        · rw [adapted_zero β h, mul_zero, abs_zero]
          exact norm_nonneg _
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_right (hl j h) (abs_nonneg _)).trans
        simpa only [OrthonormalBasis.norm_eq_one, one_mul] using
          abs_real_inner_le_norm (adapted β j) (β i)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact_mod_cast (card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin _)
  have he : (∑ j ∈ univ.erase i, f j) + f i = ⟪z, β i⟫_ℝ :=
    (sum_erase_add _ f (mem_univ i)).trans (adapted_sum β z i)
  have hb := (abs_sub ⟪z, β i⟫_ℝ (∑ j ∈ univ.erase i, f j)).trans (add_le_add hh ht)
  rw [← he, add_sub_cancel_left, ← add_mul] at hb
  calc
    _ = |f i| * height (primal β) i := by
      unfold f
      rw [abs_mul, mul_assoc, mul_comm _ (height _ _), adapted_diagonal, mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (height_nonneg _ _)).trans_eq (by ring)

private def bins (r : ℕ) (i : Fin s) : ℕ :=
  ⌈10 * ((r : ℝ) + 1) * (height (primal β) i * ‖β i‖)⌉₊

private lemma bins_pos (r : ℕ) (i : Fin s) : 0 < (bins β r i : ℤ) := by
  have h := height_dual β i
  have h' : 0 < height (primal β) i * ‖β i‖ := lt_of_lt_of_le zero_lt_one h
  unfold bins
  exact_mod_cast Nat.ceil_pos.mpr (by positivity :
    0 < 10 * ((r : ℝ) + 1) * (height (primal β) i * ‖β i‖))

private def code (r q : ℕ) (z : E) (i : Fin s) : ℤ :=
  if q ≤ i.val then ⌊⟪adapted β i, z⟫_ℝ⌋ % (bins β r i : ℤ) else 0

private lemma floor_error {x y : ℝ} {n : ℕ} (he : ⌊x⌋ % (n : ℤ) = ⌊y⌋ % (n : ℤ))
    (hb : |x - y| + 1 ≤ n) : ⌊x⌋ = ⌊y⌋ := by
  have hd : (n : ℤ) ∣ ⌊y⌋ - ⌊x⌋ := Int.modEq_iff_dvd.mp he
  have ha : |(⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)| < n := by
    have hx := Int.floor_le x
    have hy := Int.floor_le y
    have hx' := Int.lt_floor_add_one x
    have hy' := Int.lt_floor_add_one y
    rw [abs_lt]
    constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  have hi : |⌊y⌋ - ⌊x⌋| < (n : ℤ) := by exact_mod_cast ha
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_lt] at hi; omega))).symm

private lemma floor_close {x y : ℝ} (he : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  rw [he] at hx hx'
  rw [abs_le]
  constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]

private lemma code_close (hs : s ≤ r) {z w : E}
    (hh : ∀ i : Fin s, q ≤ i.val → |⟪z-w, β i⟫_ℝ| ≤ 8 * Real.sqrt r * ‖β i‖)
    (he : code β r q z = code β r q w) :
    ∀ i : Fin s, q ≤ i.val → |⟪adapted β i, z-w⟫_ℝ| ≤ 1 := by
  let B := univ.filter (fun i : Fin s => q ≤ i.val ∧ 1 < |⟪adapted β i, z-w⟫_ℝ|)
  intro k hk
  by_contra! hbad
  have hn : B.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, hk, hbad⟩⟩
  let i := B.max' hn
  have hi := (mem_filter.mp (B.max'_mem hn)).2
  change q ≤ i.val ∧ 1 < |⟪adapted β i, z-w⟫_ℝ| at hi
  have hl : ∀ j, i < j → |⟪adapted β j, z-w⟫_ℝ| ≤ 1 := by
    intro j hj
    by_contra! h
    exact hj.not_ge (B.le_max' _ (mem_filter.mpr
      ⟨mem_univ _, hi.1.trans (Fin.le_def.mp hj.le), h⟩))
  have hb := adapted_bound β (z-w) (hh i hi.1) hl
  have hn' := congrFun he i
  simp only [code, if_pos hi.1] at hn'
  apply hi.2.not_ge
  rw [inner_sub_right]
  apply floor_close
  apply floor_error hn'
  rw [← inner_sub_right]
  apply le_trans _ (Nat.le_ceil _)
  have hr : Real.sqrt r ≤ (r : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (r : ℝ)]⟩
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hp := height_dual β i
  refine (add_le_add hb hp).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- The displacement after dropping the first q orthogonal coordinates. -/
def tailComponent (q : ℕ) (z : E) : E :=
  ∑ i ∈ (initial s q)ᶜ, ⟪adapted β i, z⟫_ℝ • adapted β i

private lemma tail_distance {z : E}
    (h : ∀ i : Fin s, q ≤ i.val → |⟪adapted β i, z⟫_ℝ| ≤ 1) :
    ‖tailComponent β q z‖ ≤ Real.sqrt s := by
  apply Real.le_sqrt_of_sq_le
  rw [← (adapted β).sum_sq_inner_right]
  calc
    _ ≤ ∑ _i : Fin s, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [tailComponent, inner_sum, real_inner_smul_right, OrthonormalBasis.inner_eq_ite,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_compl, mem_initial, not_lt]
      split_ifs with hi
      · have hx := h i hi
        nlinarith [sq_abs ⟪adapted β i, z⟫_ℝ, abs_nonneg ⟪adapted β i, z⟫_ℝ]
      · norm_num
    _ = _ := by simp

private lemma code_count (A : Finset E) (r q : ℕ) :
    ((A.image (code β r q)).card : ℝ) ≤ (11 * ((r : ℝ) + 1))^s *
      ∏ i, height (primal β) i * ‖β i‖ := by
  let P := Fintype.piFinset (fun i => Ico (0:ℤ) (bins β r i : ℤ))
  have hsub : A.image (code β r q) ⊆ P := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := mem_image.mp hc
    refine Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ?_
    have hp := bins_pos β r i
    unfold code
    split_ifs
    · exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    · exact ⟨le_rfl, hp⟩
  have hc : P.card = ∏ i, bins β r i := by
    simp [P, Fintype.card_piFinset, Int.card_Ico]
  calc
    _ ≤ (P.card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ∏ i, (bins β r i : ℝ) := by rw [hc, Nat.cast_prod]
    _ ≤ ∏ i, (11 * ((r : ℝ) + 1)) * (height (primal β) i * ‖β i‖) := by
      refine prod_le_prod (fun i _ => by positivity) fun i _ => ?_
      have hp := height_dual β i
      have h0 : 0 ≤ height (primal β) i * ‖β i‖ := zero_le_one.trans hp
      unfold bins
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h0]
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Each point lies within tail distance √s of one of the selected points.
The sole size hypothesis concerns the subproducts for the angular basis,
not the aspect ratios of individual coordinates. -/
theorem tail_cover {L : Submodule ℤ E} (x : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hβ : Submodule.span ℤ (Set.range β) = dual L)
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s))
    (hs : s ≤ r) (A : Finset E)
    (hh : ∀ z ∈ A, ∀ w ∈ A, ∀ i : Fin s, q ≤ i.val →
      |⟪z-w, β i⟫_ℝ| ≤ 8 * Real.sqrt r * ‖β i‖) :
    ∃ T ⊆ A, (T.card : ℝ) ≤ (11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) ∧
      ∀ z ∈ A, ∃ w ∈ T, ‖tailComponent β q (z-w)‖ ≤ Real.sqrt s := by
  classical
  let C := A.image (code β r q)
  have hreps : ∀ c : C, ∃ w ∈ A, code β r q w = c.val := fun c => mem_image.mp c.property
  choose f hf hf' using hreps
  refine ⟨C.attach.image f, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨c, _, rfl⟩ := mem_image.mp hw
    exact hf c
  · have hc : (C.attach.image f).card ≤ C.card := card_image_le.trans_eq card_attach
    exact (show ((C.attach.image f).card : ℝ) ≤ C.card by exact_mod_cast hc).trans
      ((code_count β A r q).trans
        (mul_le_mul_of_nonneg_left (tail_height x β hx hβ hd univ) (by positivity)))
  · intro z hz
    let c : C := ⟨code β r q z, mem_image_of_mem _ hz⟩
    refine ⟨f c, mem_image_of_mem _ (mem_attach _ _), tail_distance β ?_⟩
    exact code_close β hs (hh z hz (f c) (hf c)) (hf' c).symm


private lemma drop_prefix (q : ℕ) (z : E) :
    z - tailComponent β q z ∈ Submodule.span ℝ (primal β '' (initial s q : Set (Fin s))) := by
  have he : (∑ i ∈ initial s q, ⟪adapted β i, z⟫_ℝ • adapted β i) +
      tailComponent β q z = z := by
    rw [tailComponent, sum_add_sum_compl]
    exact (adapted β).sum_repr' z
  rw [← eq_sub_iff_add_eq.mpr he]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have ho : (adapted β : Fin s → E) = gramSchmidtNormed ℝ (primal β) := by
    funext k
    apply gramSchmidtOrthonormalBasis_apply
    intro he'
    have hn := gramSchmidtNormed_unit_length k (primal β).linearIndependent
    rw [he', norm_zero] at hn
    exact zero_ne_one hn
  have hs : Submodule.span ℝ (adapted β '' Set.Iic i) =
      Submodule.span ℝ (primal β '' Set.Iic i) := by
    rw [ho, span_gramSchmidtNormed, span_gramSchmidt_Iic]
  have hsub : Set.Iic i ⊆ (initial s q : Set (Fin s)) := by
    intro j hj
    exact mem_initial.mpr ((Fin.le_def.mp hj).trans_lt (mem_initial.mp hi))
  apply Submodule.span_mono (Set.image_mono hsub)
  rw [← hs]
  exact Submodule.subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩

variable {G : Type} [AddCommGroup G] (F : Frame G r)
    (b : Basis (Fin s) ℝ (relSpace F))

lemma prefix_projection_le (q : ℕ) (z : relSpace F) :
    ‖(prefixSpace F b q)ᗮ.starProjection z.val‖ ≤ ‖tailComponent b q z‖ := by
  let V := prefixSpace F b q
  have hh : Vᗮ.starProjection (z.val - (tailComponent b q z).val) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact ⟨_, drop_prefix b q z, rfl⟩
  rw [map_sub, sub_eq_zero] at hh
  rw [hh]
  exact Vᗮ.norm_starProjection_apply_le _

/-- For the actual flag used by the projection construction, the same
centres cover after projecting away the first q relations. -/
theorem projected_tail_cover (x : Basis (Fin s) ℝ (relSpace F))
    (hx : ∀ i, x i ∈ relLattice F)
    (hβ : Submodule.span ℤ (Set.range b) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖b i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s))
    (hs : s ≤ r) (A : Finset (relSpace F))
    (hh : ∀ z ∈ A, ∀ i : Fin s, q ≤ i.val →
      |⟪z, b i⟫_ℝ| ≤ 4 * Real.sqrt r * ‖b i‖) :
    ∃ T ⊆ A, (T.card : ℝ) ≤ (11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) ∧
      ∀ z ∈ A, ∃ w ∈ T, ‖(prefixSpace F b q)ᗮ.starProjection (z.val-w.val)‖ ≤ Real.sqrt r := by
  have hp : ∀ z ∈ A, ∀ w ∈ A, ∀ i : Fin s, q ≤ i.val →
      |⟪z-w, b i⟫_ℝ| ≤ 8 * Real.sqrt r * ‖b i‖ := by
    intro z hz w hw i hi
    rw [inner_sub_left]
    exact (abs_sub _ _).trans ((add_le_add (hh z hz i hi) (hh w hw i hi)).trans_eq (by ring))
  obtain ⟨T, ht, hc, hv⟩ := tail_cover b x hx hβ hd hs A hp
  refine ⟨T, ht, hc, fun z hz => ?_⟩
  obtain ⟨w, hw, hd'⟩ := hv z hz
  exact ⟨w, hw, (prefix_projection_le F b q (z-w)).trans
    (hd'.trans (Real.sqrt_le_sqrt (by exact_mod_cast hs)))⟩

variable {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ (relSpace F)ᗮ)

private def outerCode (u : (relSpace F)ᗮ) (i : Fin d) := ⌊⟪e i, u⟫_ℝ⌋

private lemma outer_dist {u v : (relSpace F)ᗮ}
    (he : outerCode F e u = outerCode F e v) : ‖u-v‖ ^ 2 ≤ (d : ℝ) := by
  rw [← e.sum_sq_inner_right]
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have h : |⟪e i, u-v⟫_ℝ| ≤ 1 := by
        rw [inner_sub_right]
        exact floor_close (congrFun he i)
      nlinarith [sq_abs ⟪e i, u-v⟫_ℝ, abs_nonneg ⟪e i, u-v⟫_ℝ]
    _ = _ := by simp

private lemma outer_count (A : Finset (relSpace F)ᗮ)
    (ha : ∀ u ∈ A, ∀ i, |⟪e i, u⟫_ℝ| ≤ 4 * Real.sqrt r) :
    ((A.image (outerCode F e)).card : ℝ) ≤ (8*((r:ℝ)+1)+1)^d := by
  let m : ℤ := 4*((r:ℤ)+1)
  let P := Fintype.piFinset (fun _ : Fin d => Icc (-m) m)
  have hsub : A.image (outerCode F e) ⊆ P := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have hr : Real.sqrt r ≤ (r : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (r : ℝ)]⟩
    have hb := abs_le.mp (ha u hu i)
    unfold outerCode m
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · refine (Int.floor_le_floor (b := ((4*((r:ℤ)+1) : ℤ) : ℝ)) ?_).trans ?_
      · push_cast
        linarith
      · simp only [Int.floor_intCast, le_refl]
  have hc : (Icc (-m) m).card = 8*(r+1)+1 := by
    rw [Int.card_Icc]
    unfold m
    omega
  apply (show ((A.image (outerCode F e)).card : ℝ) ≤ P.card by
    exact_mod_cast card_le_card hsub).trans_eq
  simp [P, Fintype.card_piFinset, hc]

private lemma joint_dist (q : ℕ) (z : relSpace F) (u : (relSpace F)ᗮ)
    (hs : s + d ≤ r) (hz : ‖tailComponent b q z‖ ≤ Real.sqrt s)
    (hu : ‖u‖ ^ 2 ≤ (d:ℝ)) :
    ‖(prefixSpace F b q)ᗮ.starProjection (z.val + u.val)‖ ≤ Real.sqrt r := by
  let V := prefixSpace F b q
  let y := tailComponent b q z
  have hh : Vᗮ.starProjection (z.val - y.val) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact ⟨_, drop_prefix b q z, rfl⟩
  rw [map_sub, sub_eq_zero] at hh
  rw [map_add, hh, ← map_add]
  apply (Vᗮ.norm_starProjection_apply_le _).trans
  apply Real.le_sqrt_of_sq_le
  rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((Submodule.mem_orthogonal _ _).mp u.property y.val y.property), ← pow_two, ← pow_two]
  have hy : ‖y‖ ^ 2 ≤ (s:ℝ) := (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq
    (Real.sq_sqrt (by positivity))
  exact (add_le_add hy hu).trans (by exact_mod_cast hs)

/-- A simultaneous cover in the relation space and its orthogonal complement.
The centres are indices of the original points, so both coordinates use the
same representative. -/
theorem cluster_cover {ι : Type} (A : Finset ι) (z : ι → relSpace F)
    (u : ι → (relSpace F)ᗮ) (x : Basis (Fin s) ℝ (relSpace F))
    (hx : ∀ i, x i ∈ relLattice F)
    (hβ : Submodule.span ℤ (Set.range b) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖b i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s))
    (hs : s + d ≤ r)
    (hh : ∀ a ∈ A, ∀ i : Fin s, q ≤ i.val →
      |⟪z a, b i⟫_ℝ| ≤ 4 * Real.sqrt r * ‖b i‖)
    (hu : ∀ a ∈ A, ∀ i, |⟪e i, u a⟫_ℝ| ≤ 4 * Real.sqrt r) :
    ∃ T ⊆ A, (T.card : ℝ) ≤ (11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) *
      (8*((r:ℝ)+1)+1)^d ∧ ∀ a ∈ A, ∃ t ∈ T,
        ‖(prefixSpace F b q)ᗮ.starProjection ((z a-z t).val + (u a-u t).val)‖ ≤ Real.sqrt r := by
  classical
  let f := fun a => (code b r q (z a), outerCode F e (u a))
  let C := A.image f
  have hreps : ∀ c : C, ∃ t ∈ A, f t = c.val := fun c => mem_image.mp c.property
  choose g hg hg' using hreps
  refine ⟨C.attach.image g, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨c, _, rfl⟩ := mem_image.mp ht
    exact hg c
  · have hsub : C ⊆ ((A.image z).image (code b r q)) ×ˢ ((A.image u).image (outerCode F e)) := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      exact mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ ha),
        mem_image_of_mem _ (mem_image_of_mem _ ha)⟩
    have hc := (show (C.attach.image g).card ≤ C.card from card_image_le.trans_eq card_attach).trans
      ((card_le_card hsub).trans_eq (card_product _ _))
    have hu' := outer_count F e (A.image u) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      exact hu a ha)
    have hz' := (code_count b (A.image z) r q).trans
      (mul_le_mul_of_nonneg_left (tail_height x b hx hβ hd univ) (by positivity))
    exact le_trans (by exact_mod_cast hc) (mul_le_mul hz' hu' (by positivity) (by positivity))
  · intro a ha
    let c : C := ⟨f a, mem_image_of_mem _ ha⟩
    have he : f a = f (g c) := (hg' c).symm
    refine ⟨g c, mem_image_of_mem _ (mem_attach _ _), joint_dist F b q _ _ hs
      (tail_distance b (code_close b (by omega : s ≤ r) ?_ (congrArg Prod.fst he)))
      (outer_dist F e (congrArg Prod.snd he))⟩
    intro i hi
    rw [inner_sub_left]
    exact (abs_sub _ _).trans ((add_le_add (hh a ha i hi) (hh _ (hg c) i hi)).trans_eq (by ring))

/-- Apply the joint cover to chosen grid lifts. A common translation cancels
when comparing each lift with the representative of its cell. -/
theorem grid_cluster_cover {ι : Type} (A : Finset ι) (y : ι → Grid r)
    (z : ι → relSpace F) (u : ι → (relSpace F)ᗮ) (p : EuclideanSpace ℝ (Fin r))
    (hy : ∀ a ∈ A, Projection.coords F (y a) = p + (z a).val + (u a).val)
    (x : Basis (Fin s) ℝ (relSpace F))
    (hx : ∀ i, x i ∈ relLattice F)
    (hβ : Submodule.span ℤ (Set.range b) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖b i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s))
    (hs : s + d ≤ r)
    (hh : ∀ a ∈ A, ∀ i : Fin s, q ≤ i.val →
      |⟪z a, b i⟫_ℝ| ≤ 4 * Real.sqrt r * ‖b i‖)
    (hu : ∀ a ∈ A, ∀ i, |⟪e i, u a⟫_ℝ| ≤ 4 * Real.sqrt r) :
    ∃ T ⊆ A, (T.card : ℝ) ≤ (11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) *
      (8*((r:ℝ)+1)+1)^d ∧ ∀ a ∈ A, ∃ t ∈ T,
        ‖Projection.project (Projection.coords F) (prefixSpace F b q) (y a-y t)‖ ≤ Real.sqrt r := by
  obtain ⟨T, ht, hc, hv⟩ := cluster_cover F b e A z u x hx hβ hd hs hh hu
  refine ⟨T, ht, hc, fun a ha => ?_⟩
  obtain ⟨t, hta, hd'⟩ := hv a ha
  refine ⟨t, hta, ?_⟩
  have he : Projection.coords F (y a-y t) = (z a-z t).val + (u a-u t).val := by
    rw [map_sub, hy a ha, hy t (ht hta), Submodule.coe_sub, Submodule.coe_sub]
    abel
  change ‖(prefixSpace F b q)ᗮ.starProjection (Projection.coords F (y a-y t))‖ ≤ _
  rw [he]
  exact hd'

end Bukh.Rank.Dual
