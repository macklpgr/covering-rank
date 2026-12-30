import Research.Dual

/-! The subspace for a prefix of angular coordinates is spanned by the
corresponding primal basis vectors. Its integer cost for projection is a
product of rounded orthogonal heights. We bound this product by the lengths
of the corresponding successive minima, up to a factor depending on rank. -/

noncomputable section
namespace Bukh.Rank.Dual

open Finset Module InnerProductSpace
open scoped InnerProductSpace

variable {s r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nd : LinearMap.BilinForm.Nondegenerate (innerₗ E) := by
  constructor <;> intro x hx <;> exact inner_self_eq_zero.mp (hx x)

/-- The real basis dual to the angular coordinate functions. -/
def primal (β : Basis (Fin s) ℝ E) : Basis (Fin s) ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) nd β

lemma biorthogonal (β : Basis (Fin s) ℝ E) (i j : Fin s) :
    ⟪primal β i, β j⟫_ℝ = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left nd β i j

private lemma det_ge_one {L : Submodule ℤ E} (x β : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hβ : Submodule.span ℤ (Set.range β) = dual L) :
    1 ≤ |(primal β).det x| := by
  let M : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => coords β (x j) i
  have he : (M.det : ℝ) = (primal β).det x := by
    rw [Int.cast_det, Basis.det_apply]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply]
    exact (coords_spec β hβ (hx j) i).trans
      (LinearMap.BilinForm.dualBasis_repr_apply nd β (x j) i).symm
  have hn : M.det ≠ 0 := by
    intro h
    exact (Basis.isUnit_det (primal β) x).ne_zero (by rw [← he, h, Int.cast_zero])
  rw [← he, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

variable [FiniteDimensional ℝ E]

private def ortho (b : Basis (Fin s) ℝ E) : OrthonormalBasis (Fin s) ℝ E :=
  gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) b

/-- Absolute diagonal entries in Gram-Schmidt coordinates. -/
def height (b : Basis (Fin s) ℝ E) (i : Fin s) : ℝ := |⟪ortho b i, b i⟫_ℝ|

lemma height_nonneg (b : Basis (Fin s) ℝ E) (i : Fin s) : 0 ≤ height b i := abs_nonneg _

private lemma prod_height (b : Basis (Fin s) ℝ E) (f : OrthonormalBasis (Fin s) ℝ E) :
    ∏ i, height b i = |f.toBasis.det b| := by
  have he : |f.toBasis.det (ortho b).toBasis| = 1 := by
    rw [← Real.norm_eq_abs]
    exact f.det_to_matrix_orthonormalBasis (ortho b)
  rw [← f.toBasis.det_mul_det (ortho b).toBasis b, abs_mul, he, one_mul]
  unfold height ortho
  rw [gramSchmidtOrthonormalBasis_det, abs_prod]

private lemma height_le (b : Basis (Fin s) ℝ E) (i : Fin s) :
    height b i ≤ ‖b i‖ := by
  exact (abs_real_inner_le_norm (ortho b i) (b i)).trans_eq (by rw [OrthonormalBasis.norm_eq_one, one_mul])

/-- The change of basis from the primal basis to any independent family
in the lattice has nonzero integral determinant. -/
theorem total_height {L : Submodule ℤ E} (x β : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hβ : Submodule.span ℤ (Set.range β) = dual L) :
    ∏ i, height (primal β) i ≤ ∏ i, ‖x i‖ := by
  let f := ortho x
  calc
    _ = |f.toBasis.det (primal β)| := prod_height _ f
    _ ≤ |f.toBasis.det (primal β)| * |(primal β).det x| :=
      le_mul_of_one_le_right (abs_nonneg _) (det_ge_one x β hx hβ)
    _ = ∏ i, height x i := by rw [← abs_mul, Basis.det_mul_det, prod_height x f]
    _ ≤ _ := prod_le_prod (fun _ _ => height_nonneg _ _) (fun _ _ => height_le _ _)

/-- The vector left after removing the orthogonal height belongs to
the span of the preceding basis vectors. -/
private lemma remainder_mem (b : Basis (Fin s) ℝ E) (i : Fin s) :
    b i - ⟪ortho b i, b i⟫_ℝ • ortho b i ∈ Submodule.span ℝ (b '' Set.Iio i) := by
  have ho : (ortho b : Fin s → E) = gramSchmidtNormed ℝ b := by
    funext j
    apply gramSchmidtOrthonormalBasis_apply
    intro he
    have h := gramSchmidtNormed_unit_length j b.linearIndependent
    rw [he, norm_zero] at h
    exact zero_ne_one h
  have hs : Submodule.span ℝ (ortho b '' Set.Iio i) = Submodule.span ℝ (b '' Set.Iio i) := by
    rw [ho, span_gramSchmidtNormed, span_gramSchmidt_Iio]
  have he := (ortho b).sum_repr' (b i)
  rw [← sum_erase_add _ _ (mem_univ i)] at he
  rw [← hs, ← eq_sub_iff_add_eq.mpr he]
  apply Submodule.sum_mem
  intro j hj
  rcases (mem_erase.mp hj).1.lt_or_gt with h|h
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)
  · have hz : ⟪ortho b j, b i⟫_ℝ = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis b) b h
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

omit [FiniteDimensional ℝ E] in
private lemma perpendicular (β : Basis (Fin s) ℝ E) {i : Fin s}
    {I : Set (Fin s)} (hi : i ∉ I) {z : E} (hz : z ∈ Submodule.span ℝ (primal β '' I)) :
    ⟪z, β i⟫_ℝ = 0 := by
  have hs : Submodule.span ℝ (primal β '' I) ≤ LinearMap.ker (innerₗ E (β i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    have hne : i ≠ j := by rintro rfl; exact hi hj
    apply LinearMap.mem_ker.mpr
    rw [innerₗ_apply_apply, real_inner_comm, biorthogonal, if_neg hne]
  rw [real_inner_comm]
  exact LinearMap.mem_ker.mp (hs hz)

/-- Pairing the height vector with the corresponding dual vector gives one. -/
theorem height_dual (β : Basis (Fin s) ℝ E) (i : Fin s) :
    1 ≤ height (primal β) i * ‖β i‖ := by
  have h := perpendicular β (show i ∉ Set.Iio i from lt_irrefl i) (remainder_mem (primal β) i)
  rw [inner_sub_left, biorthogonal, if_pos rfl, sub_eq_zero] at h
  let z := ⟪ortho (primal β) i, primal β i⟫_ℝ • ortho (primal β) i
  have he : ⟪z, β i⟫_ℝ = 1 := h.symm
  have hn : ‖z‖ = height (primal β) i := by
    unfold z
    rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
    rfl
  simpa only [he, hn, abs_one] using abs_real_inner_le_norm z (β i)

private lemma height_pos (β : Basis (Fin s) ℝ E) (i : Fin s) :
    0 < height (primal β) i := by
  by_contra! he
  have h := height_dual β i
  rw [he.antisymm (height_nonneg _ _), zero_mul] at h
  exact one_pos.not_ge h

/-- The cost paid for adjoining the primal basis vectors indexed by I. -/
def rounded (β : Basis (Fin s) ℝ E) (I : Finset (Fin s)) : ℕ :=
  ∏ i ∈ I, ⌈height (primal β) i⌉₊

/-- The cost of rounding all the heights stays within a rank-dependent
factor of the product of the corresponding minima. -/
theorem rounded_bound {L : Submodule ℤ E} (x β : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hgap : ∀ i, 2 < ‖x i‖)
    (hβ : Submodule.span ℤ (Set.range β) = dual L)
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s)) (I : Finset (Fin s)) :
    (rounded β I : ℝ) ≤ (2 * ((s : ℝ) + 1)^3)^s * ∏ i ∈ I, ‖x i‖ := by
  let J := univ.filter fun i => i ∉ I ∨ 1 < ‖β i‖
  let h := height (primal β)
  let a := fun i => if i ∈ I then (⌈h i⌉₊ : ℝ) else ‖x i‖
  let b := fun i => if i ∈ J then ‖x i‖ * ‖β i‖ else 1
  have hstep (i : Fin s) : a i ≤ (2 * h i) * b i := by
    have hp : 0 ≤ h i := height_nonneg _ _
    have hu : 1 ≤ h i * ‖β i‖ := height_dual β i
    have hm : 1 ≤ ‖x i‖ := by linarith [hgap i]
    by_cases hi : i ∈ I
    · rw [show a i = (⌈h i⌉₊ : ℝ) from if_pos hi]
      refine (Nat.ceil_lt_add_one hp).le.trans ?_
      by_cases hj : 1 < ‖β i‖
      · rw [show b i = ‖x i‖ * ‖β i‖ from if_pos (show i ∈ J from mem_filter.mpr ⟨mem_univ _, Or.inr hj⟩)]
        have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ h i * ‖β i‖ by positivity)
        have hh := le_mul_of_one_le_right hp hj.le
        linarith
      · have hiJ : i ∉ J := by simp [J, hi, hj]
        rw [show b i = 1 from if_neg hiJ]
        have := mul_le_of_le_one_right hp (not_lt.mp hj)
        linarith
    · rw [show a i = ‖x i‖ from if_neg hi,
        show b i = ‖x i‖ * ‖β i‖ from if_pos (show i ∈ J from mem_filter.mpr ⟨mem_univ _, Or.inl hi⟩)]
      linarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (x i)), norm_nonneg (x i)]
  have ha : (∏ i, a i) = (rounded β I : ℝ) * ∏ i ∈ Iᶜ, ‖x i‖ := by
    rw [← prod_mul_prod_compl I]
    congr 1
    · rw [rounded, Nat.cast_prod]
      exact prod_congr rfl fun i hi => if_pos hi
    · exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  have hb : (∏ i, b i) ≤ ((s : ℝ) + 1)^(3*s) := by
    unfold b
    rw [prod_ite_mem_eq]
    refine (hd J).trans ?_
    rw [show 3*s = s + 2*s by omega, pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) (by simpa using card_le_univ J))
  apply le_of_mul_le_mul_right _ (prod_pos (s := Iᶜ) (fun i _ => norm_pos_iff.mpr (x.ne_zero i)))
  rw [← ha, mul_assoc, prod_mul_prod_compl]
  calc
    _ ≤ ∏ i, ((2 * h i) * b i) := by
      refine prod_le_prod ?_ (fun i _ => hstep i)
      intro i _
      unfold a
      split <;> positivity
    _ = (2 : ℝ)^s * (∏ i, h i) * (∏ i, b i) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ 2^s * (∏ i, ‖x i‖) * ((s : ℝ) + 1)^(3*s) := by
      have hbn : 0 ≤ ∏ i, b i := prod_nonneg fun i _ => by unfold b; split <;> positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (total_height x β hx hβ) (by positivity))
        hb hbn (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- The angular widths times the matching heights control the volume loss
in the unprojected directions. This holds on arbitrary subfamilies. -/
theorem tail_height {L : Submodule ℤ E} (x β : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hβ : Submodule.span ℤ (Set.range β) = dual L)
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s)) (I : Finset (Fin s)) :
    (∏ i ∈ I, height (primal β) i * ‖β i‖) ≤ ((s : ℝ) + 1)^(3*s) := by
  calc
    _ ≤ ∏ i, height (primal β) i * ‖β i‖ :=
      prod_le_prod_of_subset_of_one_le (subset_univ I)
        (fun i _ => mul_nonneg (height_nonneg _ _) (norm_nonneg _))
        (fun i _ _ => height_dual β i)
    _ ≤ ∏ i, ‖x i‖ * ‖β i‖ := by
      rw [prod_mul_distrib, prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right (total_height x β hx hβ) (by positivity)
    _ ≤ _ := by
      refine (hd univ).trans ?_
      rw [card_univ, Fintype.card_fin, show 3*s = s + 2*s by omega, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- Zero-based initial segment of length q. -/
def initial (s q : ℕ) := univ.filter (fun i : Fin s => i.val < q)

@[simp] lemma mem_initial {i : Fin s} {q : ℕ} :
    i ∈ initial s q ↔ i.val < q := by simp [initial]

private lemma initial_succ (i : Fin s) :
    initial s (i.val + 1) = insert i (initial s i.val) := by
  ext j
  simp only [mem_initial, mem_insert, Fin.ext_iff]
  omega

variable {G : Type} [AddCommGroup G] (F : Frame G r)
    (β : Basis (Fin s) ℝ (relSpace F))

/-- The prefix span, regarded in the ambient r-dimensional space. -/
def prefixSpace (q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  Submodule.map (relSpace F).subtype
    (Submodule.span ℝ (primal β '' (initial s q : Set (Fin s))))

lemma prefixSpace_le (q : ℕ) : prefixSpace F β q ≤ relSpace F := by
  rintro _ ⟨z, _, rfl⟩
  exact z.property

/-- Each of the remaining angular coordinates annihilates the prefix span. -/
theorem suffix_orthogonal {q : ℕ} {i : Fin s} (hi : q ≤ i.val) :
    (β i).val ∈ (prefixSpace F β q)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨z, hz, rfl⟩
  exact perpendicular β (show i ∉ (initial s q : Set (Fin s)) by simp [hi]) hz

private lemma prefix_next (i : Fin s) :
    prefixSpace F β (i.val + 1) = prefixSpace F β i.val ⊔
      Submodule.span ℝ {(primal β i).val} := by
  rw [prefixSpace, initial_succ, coe_insert, Set.image_insert_eq, Submodule.span_insert,
    Submodule.map_sup, Submodule.map_span, Set.image_singleton, sup_comm]
  rfl

private lemma prefix_new (i : Fin s) : (primal β i).val ∉ prefixSpace F β i.val := by
  intro h
  have he : ⟪primal β i, β i⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (suffix_orthogonal F β le_rfl) _ h
  rw [biorthogonal, if_pos rfl] at he
  exact one_ne_zero he

private lemma project_height (i : Fin s) (z : Grid r)
    (hz : Projection.coords F z = (primal β i).val) :
    ‖Projection.project (Projection.coords F) (prefixSpace F β i.val) z‖ ≤
      height (primal β) i := by
  let V := prefixSpace F β i.val
  let e := ortho (primal β) i
  let t := ⟪e, primal β i⟫_ℝ
  have hmem : (primal β i).val - (t • e).val ∈ V := by
    refine ⟨primal β i - t • e, ?_, rfl⟩
    have he : (initial s i.val : Set (Fin s)) = Set.Iio i := by
      ext j
      rw [mem_coe, mem_initial, Set.mem_Iio]
      rfl
    rw [he]
    exact remainder_mem (primal β) i
  have hh : Vᗮ.starProjection ((primal β i).val - (t • e).val) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hmem
  rw [map_sub, sub_eq_zero] at hh
  change ‖Vᗮ.starProjection (Projection.coords F z)‖ ≤ _
  rw [hz, hh]
  refine (Vᗮ.norm_starProjection_apply_le _).trans_eq ?_
  change ‖t • e‖ = _
  rw [norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 from OrthonormalBasis.norm_eq_one _ _, mul_one]
  rfl

/-- Adjoin the dual-to-angular basis one relation at a time. -/
theorem prefix_flag (hr : 1 ≤ r)
    (hγ : ∀ i, primal β i ∈ relLattice F) (q : ℕ) (hq : q ≤ s) :
    finrank ℝ (prefixSpace F β q) = q ∧
    Projection.Flag (F.H.comap F.φ) (Projection.coords F) (2 * Real.sqrt r)
      (prefixSpace F β q) (rounded β (initial s q)) := by
  induction q with
  | zero =>
    have h : initial s 0 = ∅ := by ext; simp
    rw [prefixSpace, h, coe_empty, Set.image_empty, Submodule.span_empty, Submodule.map_bot,
      finrank_bot, rounded, prod_empty]
    exact ⟨rfl, .start⟩
  | succ q ih =>
    let i : Fin s := ⟨q, hq⟩
    obtain ⟨hd, hf⟩ := ih (by omega)
    obtain ⟨z, hz, he⟩ := (rel_mem F).mp (hγ i)
    have hn : Projection.coords F z ∉ prefixSpace F β q := by
      rw [he]
      exact prefix_new F β i
    have hk := Nat.ceil_pos.mpr (height_pos β i)
    have hlen : ‖Projection.project (Projection.coords F) (prefixSpace F β q) z‖ ≤
        (⌈height (primal β) i⌉₊ : ℝ) * (2 * Real.sqrt r) := by
      have hsr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      exact (project_height F β i z he).trans ((Nat.le_ceil _).trans
        (le_mul_of_one_le_right (by positivity) (by linarith)))
    have hstep := hf.step z hz hn _ hk hlen
    have hs : prefixSpace F β (q + 1) = prefixSpace F β q ⊔
        Submodule.span ℝ {Projection.coords F z} := by rw [he]; exact prefix_next F β i
    rw [hs, Submodule.finrank_sup_span_singleton hn, hd]
    have he' : initial s (q + 1) = insert i (initial s q) := initial_succ i
    rw [he', rounded, prod_insert (by simp [i])]
    exact ⟨rfl, hstep⟩

/-- Primal basis elements genuinely are relations. -/
theorem primal_mem (x : Basis (Fin s) ℝ (relSpace F)) (hx : Greedy (relLattice F) x)
    (hβ : Submodule.span ℤ (Set.range β) = dual (relLattice F)) :
    ∀ i, primal β i ∈ relLattice F := by
  have hb (i : Fin s) : β i ∈ dual (relLattice F) := by
    rw [← hβ]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hspan : Submodule.span ℤ (Set.range (primal β)) = relLattice F := by
    rw [primal, ← LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ _) nd, hβ]
    exact dual_dual x β hx.1 hb hx.ordered
  intro i
  rw [← hspan]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- One dual basis works for every prefix. The projection has codimension q,
annihilates the first q primal vectors, and leaves the remaining angular
functionals unchanged. Its integer cost includes the ceiling on every height. -/
theorem projection_flags (hr : 1 ≤ r) :
    ∃ (s : ℕ) (x β : Basis (Fin s) ℝ (relSpace F)), s ≤ r ∧
      Greedy (relLattice F) x ∧ (∀ i, 2 < ‖x i‖) ∧
      Submodule.span ℤ (Set.range β) = dual (relLattice F) ∧
      Set.BijOn (coords β) (relLattice F : Set (relSpace F)) Set.univ ∧
      (∀ I : Finset (Fin s), (∏ i ∈ I, ‖x i‖ * ‖β i‖) ≤
        (s : ℝ) ^ I.card * ((s : ℝ) + 1)^(2*s)) ∧
      ∀ q ≤ s, finrank ℝ (prefixSpace F β q) = q ∧
        (∀ i : Fin s, q ≤ i.val → (β i).val ∈ (prefixSpace F β q)ᗮ) ∧
        Projection.Flag (F.H.comap F.φ) (Projection.coords F) (2 * Real.sqrt r)
          (prefixSpace F β q) (rounded β (initial s q)) ∧
        (rounded β (initial s q) : ℝ) ≤
          (2 * ((s : ℝ) + 1)^3)^s * ∏ i ∈ initial s q, ‖x i‖ := by
  obtain ⟨s, x, b, hs, hx, hgap, hb, hbij, hd, _⟩ := frame_basis F hr
  refine ⟨s, x, b, hs, hx, hgap, hb, hbij, hd, ?_⟩
  intro q hq
  obtain ⟨hdim, hflag⟩ := prefix_flag F b hr (primal_mem F b x hx hb) q hq
  exact ⟨hdim, fun i hi => suffix_orthogonal F b hi, hflag,
    rounded_bound x b hx.1 hgap hb hd _⟩

end Bukh.Rank.Dual
