import Research.ProjectionSize
import Research.Expansion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Integral pairings and coordinates of a dual lattice. All ranks are
computed in the real span of the relation group. Indices start at zero,
so the partner of index i is Fin.rev i. -/

noncomputable section
namespace Bukh.Rank.Dual

open Finset Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s r : ℕ}

/-- Integral dual for the real inner product. -/
def dual (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

lemma mem_dual {L : Submodule ℤ E} {y : E} :
    y ∈ dual L ↔ ∀ x ∈ L, ∃ z : ℤ, (z : ℝ) = ⟪x, y⟫_ℝ := by
  rw [dual, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [Submodule.mem_one, innerₗ_apply_apply, algebraMap_int_eq, eq_intCast]
  simp_rw [real_inner_comm y]

private lemma nondegenerate : LinearMap.BilinForm.Nondegenerate (innerₗ E) := by
  constructor <;> intro x hx <;> exact inner_self_eq_zero.mp (hx x)

/-- Any two independent families with more than dim E vectors in total
have a nonorthogonal pair. -/
private lemma nonorthogonal [FiniteDimensional ℝ E] {ι κ : Type}
    [Fintype ι] [Fintype κ] {u : ι → E} {v : κ → E}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (h : finrank ℝ E < Fintype.card ι + Fintype.card κ) :
    ∃ i j, ⟪u i, v j⟫_ℝ ≠ 0 := by
  by_contra! he
  let U := Submodule.span ℝ (Set.range u)
  let V := Submodule.span ℝ (Set.range v)
  have hsub : V ≤ Uᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    simp only [sum_inner, real_inner_smul_left, he, mul_zero, sum_const_zero]
  rw [← finrank_span_eq_card hu, ← finrank_span_eq_card hv] at h
  exact h.not_ge ((add_le_add_right (Submodule.finrank_mono hsub) (finrank ℝ U)).trans_eq
    U.finrank_add_finrank_orthogonal)

/-- A pair of prefixes of lengths i+1 and s-i has a nonzero integral
pairing. Thus the corresponding ordered norm bounds have product at least one. -/
theorem transference {L : Submodule ℤ E} (x y : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ dual L)
    (hμ : Monotone (fun i => ‖x i‖)) (hν : Monotone (fun i => ‖y i‖)) (i : Fin s) :
    1 ≤ ‖x i‖ * ‖y i.rev‖ := by
  let := x.finiteDimensional_of_finite
  have hdim : finrank ℝ E < Fintype.card (Set.Iic i) + Fintype.card (Set.Iic i.rev) := by
    rw [finrank_eq_card_basis x, Fintype.card_fin, Fintype.card_Iic, Fintype.card_Iic,
      Fin.card_Iic, Fin.card_Iic, Fin.val_rev]
    omega
  obtain ⟨j, k, hne⟩ := nonorthogonal
    (x.linearIndependent.comp (fun j : Set.Iic i => j.val) Subtype.val_injective)
    (y.linearIndependent.comp (fun k : Set.Iic i.rev => k.val) Subtype.val_injective) hdim
  change ⟪x j, y k⟫_ℝ ≠ 0 at hne
  obtain ⟨z, hz⟩ := mem_dual.mp (hy k) _ (hx j)
  have hz' : z ≠ 0 := by
    intro h
    apply hne
    rw [← hz, h, Int.cast_zero]
  calc
    1 ≤ |⟪x j, y k⟫_ℝ| := by rw [← hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz'
    _ ≤ ‖x j‖ * ‖y k‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul (hμ j.property) (hν k.property) (norm_nonneg _) (norm_nonneg _)

/-- Finitely many dual vectors lie in a bounded ball. Their pairings
with an independent spanning family are bounded integers and determine them. -/
theorem dual_discrete {L : Submodule ℤ E} (x : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (R : ℝ) :
    {y | y ∈ dual L ∧ ‖y‖ ≤ R}.Finite := by
  let f (y : E) (i : Fin s) := ⌊⟪x i, y⟫_ℝ⌋
  have he (y : E) (hy : y ∈ dual L) (i : Fin s) : (f y i : ℝ) = ⟪x i, y⟫_ℝ := by
    obtain ⟨z, hz⟩ := mem_dual.mp hy _ (hx i)
    simp only [f, ← hz, Int.floor_intCast]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ (Set.Finite.pi' fun i : Fin s =>
    Set.finite_Icc (-⌈‖x i‖ * R⌉) ⌈‖x i‖ * R⌉)
  · intro y hy i
    have h := (abs_real_inner_le_norm (x i) y).trans
      ((mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)).trans (Int.le_ceil _))
    rw [← he _ hy.1, ← Int.cast_abs] at h
    exact Set.mem_Icc.mpr (abs_le.mp (Int.cast_le.mp h))
  · intro y hy z hz hyz
    apply ext_inner_left ℝ
    intro u
    rw [← x.sum_repr u, sum_inner, sum_inner]
    refine sum_congr rfl ?_
    intro i _
    rw [real_inner_smul_left, real_inner_smul_left, ← he _ hy.1, ← he _ hz.1, hyz]

section short

variable {L : Submodule ℤ E} (y : Basis (Fin s) ℝ E)
    (hy : ∀ i, y i ∈ L) (hν : Monotone (fun i => ‖y i‖))

/-- Reduce all coordinates modulo the integer span of y. -/
private def reduce (x : E) : E := x - ∑ j, ⌊y.coord j x⌋ • y j

include hy in
private lemma reduce_mem {x : E} (hx : x ∈ L) : reduce y x ∈ L :=
  L.sub_mem hx (L.sum_mem fun j _ => L.smul_mem _ (hy j))

private lemma coord_reduce (x : E) (i : Fin s) :
    y.coord i (reduce y x) = Int.fract (y.coord i x) := by
  rw [reduce, map_sub, map_sum]
  simp only [← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul, Basis.coord_apply,
    Basis.repr_self_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rfl

include hν in
private lemma reduce_bound (i : Fin s) {x : E} (hx : ∀ j, i < j → y.coord j x = 0) :
    ‖reduce y x‖ ≤ (s : ℝ) * ‖y i‖ := by
  calc
    ‖reduce y x‖ = ‖∑ j, y.coord j (reduce y x) • y j‖ := by
      simp only [Basis.coord_apply, y.sum_repr]
    _ ≤ ∑ _j : Fin s, ‖y i‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      rw [coord_reduce, norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
      rcases le_or_gt j i with h|h
      · exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hν h)
      · simp [hx j h]
    _ = _ := by simp

/- At each stage a shortest positive coefficient can be chosen inside a
bounded ball. Reduction of the previous coordinates proves global minimality. -/
include hy hν in
private lemma least_coordinate (hd : ∀ R : ℝ, {x | x ∈ L ∧ ‖x‖ ≤ R}.Finite) (i : Fin s) :
    ∃ v ∈ L, ‖v‖ ≤ (s : ℝ) * ‖y i‖ ∧ 0 < y.coord i v ∧
      (∀ j, i < j → y.coord j v = 0) ∧
      ∀ x ∈ L, (∀ j, i < j → y.coord j x = 0) → 0 < y.coord i x →
        y.coord i v ≤ y.coord i x := by
  classical
  let V := (hd (s * ‖y i‖)).toFinset.filter
    (fun v => 0 < y.coord i v ∧ ∀ j, i < j → y.coord j v = 0)
  have hV : y i ∈ V := by
    refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hy i, ?_⟩, ?_, ?_⟩
    · exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast i.pos)
    · simp
    · intro j hj
      simp [Basis.coord_apply, hj.ne]
  obtain ⟨v, hv, hmin⟩ := V.exists_min_image (y.coord i) ⟨_, hV⟩
  obtain ⟨hv, hv₀, hv'⟩ := mem_filter.mp hv
  obtain ⟨hvL, hvlen⟩ := (Set.Finite.mem_toFinset _).mp hv
  refine ⟨v, hvL, hvlen, hv₀, hv', ?_⟩
  intro x hx hx' hpos
  have hle : y.coord i v ≤ 1 := by simpa using hmin _ hV
  rcases le_or_gt 1 (y.coord i x) with ht|ht
  · exact hle.trans ht
  have he : y.coord i (reduce y x) = y.coord i x := by
    rw [coord_reduce, Int.fract_eq_self.mpr ⟨hpos.le, ht⟩]
  rw [← he]
  apply hmin
  refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
    ⟨reduce_mem y hy hx, reduce_bound y hν i hx'⟩, he.symm ▸ hpos, ?_⟩
  intro j hj
  rw [coord_reduce, hx' j hj]
  simp

include hy hν in
/-- Build an integer basis from independent vectors y ordered by length.
The i-th vector has norm at most s times the i-th given length. -/
theorem short_basis (hd : ∀ R : ℝ, {x | x ∈ L ∧ ‖x‖ ≤ R}.Finite) :
    ∃ b : Basis (Fin s) ℝ E, Submodule.span ℤ (Set.range b) = L ∧
      ∀ i, ‖b i‖ ≤ (s : ℝ) * ‖y i‖ := by
  choose v hv hlen hpos ht hmin using least_coordinate y hy hν hd
  let M := Submodule.span ℤ (Set.range v)
  have hgen (n : ℕ) (hn : n ≤ s) (x : E) (hx : x ∈ L)
      (h : ∀ i : Fin s, n ≤ i.val → y.coord i x = 0) : x ∈ M := by
    induction n generalizing x with
    | zero =>
      have he : x = 0 := by
        rw [← y.sum_repr x]
        exact sum_eq_zero fun i _ => by rw [← Basis.coord_apply, h i (Nat.zero_le _), zero_smul]
      rw [he]
      exact M.zero_mem
    | succ n ih =>
      let i : Fin s := ⟨n, hn⟩
      let a := y.coord i (v i)
      let q := ⌊y.coord i x / a⌋
      let z := x - q • v i
      have ha : 0 < a := hpos i
      have hz : z ∈ L := L.sub_mem hx (L.smul_mem q (hv i))
      have ht' : ∀ j, i < j → y.coord j z = 0 := by
        intro j hj
        rw [show z = x - q • v i from rfl, map_sub, map_zsmul, ht i j hj, smul_zero, sub_zero]
        exact h j hj
      have he : y.coord i z = y.coord i x - q * a := by
        unfold z
        rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul]
      have hzero : y.coord i z = 0 := by
        have hlo : (q : ℝ) * a ≤ y.coord i x := (le_div_iff₀ ha).mp (Int.floor_le _)
        have hhi : y.coord i x < ((q : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
        rcases (show 0 ≤ y.coord i z from he.symm ▸ sub_nonneg.mpr hlo).eq_or_lt with h0|h0
        · exact h0.symm
        · have hle : a ≤ y.coord i z := hmin i z hz ht' h0
          linarith
      have hmem : z ∈ M := by
        apply ih (by omega) z hz
        intro j hj
        rcases (show i ≤ j from hj).eq_or_lt with hji|hji
        · rw [← hji]; exact hzero
        · exact ht' j hji
      have hvM : v i ∈ M := Submodule.subset_span ⟨i, rfl⟩
      simpa only [z, sub_add_cancel] using M.add_mem hmem (M.smul_mem q hvM)
  have hML : M = L := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (fun x hx => hgen s le_rfl x hx ?_)
    · rintro _ ⟨i, rfl⟩
      exact hv i
    · intro i hi
      exact (not_le.mpr i.isLt hi).elim
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← y.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h : y i ∈ M := hML.symm ▸ hy i
    exact Submodule.span_le_restrictScalars ℤ ℝ (Set.range v) h
  let b := Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspan
    (finrank_eq_card_basis y).symm) hspan
  have he : (b : Fin s → E) = v := by ext i; exact Basis.mk_apply _ _ i
  exact ⟨b, by rw [he]; exact hML, fun i => (congrArg norm (congrFun he i)).trans_le (hlen i)⟩

end short

variable {L : Submodule ℤ E} (x y : Basis (Fin s) ℝ E)
    (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ dual L)
    (hμ : Monotone (fun i => ‖x i‖)) (hν : Monotone (fun i => ‖y i‖))

include hx hy hμ in
/-- Dualizing twice returns the original lattice. -/
theorem dual_dual : dual (dual L) = L := by
  have hd (R : ℝ) : {u | u ∈ L ∧ ‖u‖ ≤ R}.Finite := by
    apply (dual_discrete y hy R).subset
    intro u hu
    refine ⟨mem_dual.mpr ?_, hu.2⟩
    intro v hv
    rw [real_inner_comm u]
    exact mem_dual.mp hv _ hu.1
  obtain ⟨b, hb, _⟩ := short_basis x hx hμ hd
  rw [← hb]
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (innerₗ E)
    nondegenerate ⟨fun x y => real_inner_comm y x⟩ b

/-- Integer coordinates of a lattice vector in the dual pairing. -/
def coords (β : Basis (Fin s) ℝ E) (z : E) : Grid s := fun i => ⌊⟪z, β i⟫_ℝ⌋

theorem coords_spec (β : Basis (Fin s) ℝ E) (hβ : Submodule.span ℤ (Set.range β) = dual L)
    {z : E} (hz : z ∈ L) (i : Fin s) : (coords β z i : ℝ) = ⟪z, β i⟫_ℝ := by
  have hi : β i ∈ dual L := hβ ▸ Submodule.subset_span (R := ℤ)
    (s := Set.range β) ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := mem_dual.mp hi z hz
  simp only [coords, ← hk, Int.floor_intCast]

/-- All integer tuples occur, with a unique preimage. -/
theorem coords_bijective (hL : dual (dual L) = L) (β : Basis (Fin s) ℝ E)
    (hβ : Submodule.span ℤ (Set.range β) = dual L) :
    Set.BijOn (coords β) (L : Set E) Set.univ := by
  let b := LinearMap.BilinForm.dualBasis (B := innerₗ E) nondegenerate β
  have hb : Submodule.span ℤ (Set.range b) = L := by
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) nondegenerate,
      hβ]
    exact hL
  have he (z : E) (i : Fin s) : b.coord i z = ⟪z, β i⟫_ℝ :=
    LinearMap.BilinForm.dualBasis_repr_apply nondegenerate β z i
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro z hz w hw hzw
    apply b.repr.injective
    ext i
    rw [← Basis.coord_apply, ← Basis.coord_apply, he, he,
      ← coords_spec β hβ hz, ← coords_spec β hβ hw, hzw]
  · intro a _
    let z := ∑ j, a j • b j
    have hz : z ∈ L := by
      rw [← hb]
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨a, rfl⟩
    refine ⟨z, hz, ?_⟩
    ext i
    apply Int.cast_injective (α := ℝ)
    rw [coords_spec β hβ hz, ← he]
    simp only [z, map_sum, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul,
      Basis.coord_apply, Basis.repr_self_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]

include hx hy hμ hν in
/-- Ordered primal and dual independent families, with product bound C.
The dual basis and the integral bijection are conclusions. -/
theorem angular_dual {C : ℝ}
    (hprod : (∏ i, ‖x i‖) * (∏ i, ‖y i‖) ≤ C) :
    ∃ β : Basis (Fin s) ℝ E, Submodule.span ℤ (Set.range β) = dual L ∧
      Set.BijOn (coords β) (L : Set E) Set.univ ∧
      ∀ I : Finset (Fin s), (∏ i ∈ I, ‖x i‖ * ‖β i‖) ≤ (s : ℝ) ^ I.card * C := by
  obtain ⟨b, hb, hlen⟩ := short_basis y hy hν (dual_discrete x hx)
  let β := b.reindex Fin.revPerm
  have hβ : Submodule.span ℤ (Set.range β) = dual L := by
    have he : (β : Fin s → E) = b ∘ Fin.rev := by
      ext i
      simp [β]
    rw [he, Fin.rev_involutive.surjective.range_comp]
    exact hb
  refine ⟨β, hβ, coords_bijective (dual_dual x y hx hy hμ) β hβ, ?_⟩
  intro I
  have hfull : (∏ i, ‖x i‖ * ‖y i.rev‖) ≤ C := by
    rw [prod_mul_distrib]
    rw [← Equiv.prod_comp Fin.revPerm (fun i => ‖y i‖)] at hprod
    exact hprod
  have hsub : (∏ i ∈ I, ‖x i‖ * ‖y i.rev‖) ≤ C := by
    refine le_trans ?_ hfull
    exact prod_le_prod_of_subset_of_one_le (subset_univ I) (fun _ _ => by positivity)
      (fun i _ _ => transference x y hx hy hμ hν i)
  calc
    _ ≤ ∏ i ∈ I, (s : ℝ) * (‖x i‖ * ‖y i.rev‖) := by
      refine prod_le_prod (fun _ _ => by positivity) ?_
      intro i _
      rw [mul_left_comm (s : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa [β] using hlen i.rev
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- Length of the range allowed to one coordinate on a Euclidean ball. -/
def width (r : ℕ) (b : E) : ℝ := 2 * Real.sqrt r * ‖b‖

def delta (r : ℕ) (b : E) : ℝ := min (width r b) (1/8)

def window (r : ℕ) (b : E) : ℝ := width r b + delta r b

theorem range_width {u v : E} (b : E) (hu : ‖u‖ ≤ Real.sqrt r)
    (hv : ‖v‖ ≤ Real.sqrt r) :
    |⟪u, b⟫_ℝ - ⟪v, b⟫_ℝ| ≤ width r b := by
  rw [← inner_sub_left, width]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le u v).trans (by linarith)) (norm_nonneg _))

omit [InnerProductSpace ℝ E] in
lemma delta_nonneg (r : ℕ) (b : E) : 0 ≤ delta r b := by
  unfold delta width
  positivity

omit [InnerProductSpace ℝ E] in
lemma window_nonneg (r : ℕ) (b : E) : 0 ≤ window r b := by
  unfold window delta width
  positivity

omit [InnerProductSpace ℝ E] in
lemma window_bound (r : ℕ) (b : E) : window r b ≤ 4 * Real.sqrt r * ‖b‖ := by
  have h : delta r b ≤ width r b := min_le_left _ _
  unfold window
  unfold width at *
  linarith

/-- Explicit versions of the two angular size estimates, also when s = 0. -/
theorem angular_size (β : Basis (Fin s) ℝ E) {C : ℝ} (hr : 1 ≤ r)
    (hμ : ∀ i, 2 ≤ ‖x i‖)
    (hdual : ∀ I : Finset (Fin s), (∏ i ∈ I, ‖x i‖ * ‖β i‖) ≤ (s : ℝ) ^ I.card * C) :
    (∀ I : Finset (Fin s), (∏ i ∈ I, window r (β i) * ‖x i‖) ≤
      (4 * Real.sqrt r * s) ^ I.card * C) ∧
    (∏ i, window r (β i)) ≤ (16 * Real.sqrt r * (s + 1)) ^ s * C *
      ∏ i, delta r (β i) := by
  constructor
  · intro I
    calc
      _ ≤ ∏ i ∈ I, (4 * Real.sqrt r) * (‖x i‖ * ‖β i‖) := by
        refine prod_le_prod (fun i _ => mul_nonneg (window_nonneg _ _) (norm_nonneg _)) ?_
        intro i _
        rw [mul_comm (window r _), mul_left_comm (4 * _)]
        exact mul_le_mul_of_nonneg_left (window_bound _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_const, mul_pow (4 * Real.sqrt r) _, mul_assoc _ _ C]
        exact mul_le_mul_of_nonneg_left (hdual I) (by positivity)
  · let J := univ.filter fun i => 1/8 ≤ width r (β i)
    let p (i : Fin s) := if i ∈ J then ‖x i‖ * ‖β i‖ else 1
    have hC : 0 ≤ C := by
      have h := hdual ∅
      simp only [prod_empty, card_empty, pow_zero, one_mul] at h
      linarith
    have hp : (∏ i, p i) ≤ ((s : ℝ) + 1)^s * C := by
      unfold p
      rw [prod_ite_mem_eq]
      refine (hdual J).trans (mul_le_mul_of_nonneg_right ?_ hC)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (by simp) (by simpa using card_le_univ J))
    calc
      _ ≤ ∏ i, ((16 * Real.sqrt r) * p i) * delta r (β i) := by
        refine prod_le_prod (fun i _ => window_nonneg _ _) ?_
        intro i _
        by_cases hi : i ∈ J
        · have hi' := (mem_filter.mp hi).2
          rw [show p i = ‖x i‖ * ‖β i‖ from if_pos hi, delta, min_eq_right hi']
          refine (window_bound r (β i)).trans ?_
          have h := mul_le_mul_of_nonneg_right (hμ i)
            (show 0 ≤ Real.sqrt r * ‖β i‖ by positivity)
          linarith only [h]
        · have hi' : width r (β i) ≤ 1/8 := by
            exact le_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
          rw [show p i = 1 from if_neg hi, mul_one, window, delta, min_eq_left hi']
          rw [← two_mul]
          have hs : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
          exact mul_le_mul_of_nonneg_right (by linarith) (by unfold width; positivity)
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          mul_pow (16 * Real.sqrt r) _, mul_assoc _ _ C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
          (prod_nonneg (fun _ _ => delta_nonneg _ _))

end Bukh.Rank.Dual

/-! Packing in an adapted orthonormal basis and existence of successive minima. -/

namespace Bukh.Rank.Dual
open Finset Module MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {s : ℕ}

/-- Fold a packing into a fundamental parallelepiped of the lattice.
The translated pieces are disjoint even on their boundaries. -/
private lemma packed_volume [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Basis (Fin s) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L)
    {P : Set E} (hm : MeasurableSet P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, x - y ∈ L → x = y) :
    volume P ≤ volume (parallelepiped b) := by
  let v (a : Grid s) := ∑ j, a j • b j
  have hv (a : Grid s) : v a ∈ L := by
    rw [← hb]
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨a, rfl⟩
  have hc (a : Grid s) (i : Fin s) : b.coord i (v a) = (a i : ℝ) := by
    simp only [v, map_sum, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul,
      Basis.coord_apply, Basis.repr_self_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  let Q (a : Grid s) := parallelepiped b ∩ ((fun x => x + v a) ⁻¹' P)
  have hQ (a : Grid s) : MeasurableSet (Q a) :=
    b.parallelepiped.isCompact.measurableSet.inter
      (hm.preimage (continuous_id.add continuous_const).measurable)
  have hd : Pairwise (Function.onFun Disjoint Q) := by
    intro a c hne
    apply Set.disjoint_left.mpr
    intro x hxa hxc
    have ha : x + v a ∈ P := hxa.2
    have hcc : x + v c ∈ P := hxc.2
    have he := hp _ ha _ hcc (by rw [add_sub_add_left_eq_sub]; exact L.sub_mem (hv _) (hv _))
    apply hne
    ext i
    apply Int.cast_injective (α := ℝ)
    rw [← hc, ← hc, add_left_cancel he]
  have hcov : P ⊆ ⋃ a, (fun x => x + -v a) ⁻¹' Q a := by
    intro x hx
    let a : Grid s := fun i => ⌊b.coord i x⌋
    refine Set.mem_iUnion.mpr ⟨a, ?_, ?_⟩
    · rw [parallelepiped_basis_eq]
      intro i
      change b.repr (x + -v a) i ∈ Set.Icc (0 : ℝ) 1
      rw [← Basis.coord_apply, ← sub_eq_add_neg, map_sub, hc]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · change x + -v a + v a ∈ P
      simpa using hx
  calc
    volume P ≤ volume (⋃ a, (fun x => x + -v a) ⁻¹' Q a) := measure_mono hcov
    _ ≤ ∑' a, volume ((fun x => x + -v a) ⁻¹' Q a) := measure_iUnion_le _
    _ = ∑' a, volume (Q a) := tsum_congr fun a => measure_preimage_add_right _ _ _
    _ = volume (⋃ a, Q a) := (measure_iUnion hd hQ).symm
    _ ≤ _ := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

/-- The shortest vector outside each preceding real span. -/
def Greedy (L : Submodule ℤ E) (x : Basis (Fin s) ℝ E) : Prop :=
  (∀ i, x i ∈ L) ∧ ∀ i, ∀ z ∈ L,
    z ∉ Submodule.span ℝ (x '' Set.Iio i) → ‖x i‖ ≤ ‖z‖

variable {x y : Basis (Fin s) ℝ E}

lemma Greedy.ordered (h : Greedy L x) : Monotone (fun i => ‖x i‖) := by
  intro i j hij
  apply h.2 i (x j) (h.1 j)
  intro hj
  have hs : Submodule.span ℝ (x '' Set.Iio i) ≤ LinearMap.ker (x.coord j) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    have hne := (lt_of_lt_of_le (Set.mem_Iio.mp hk) hij).ne
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp [hne]
  have hz := LinearMap.mem_ker.mp (hs hj)
  simp at hz

private lemma greedy_sep (h : Greedy L x) (e : OrthonormalBasis (Fin s) ℝ E)
    (ht : ∀ i j, i < j → ⟪e j, x i⟫_ℝ = 0) {z : E} (hz : z ∈ L)
    (hsmall : ∀ i, |⟪e i, z⟫_ℝ| ≤ ‖x i‖ / (s + 1)) : z = 0 := by
  classical
  let T := univ.filter fun i => ⟪e i, z⟫_ℝ ≠ 0
  rcases T.eq_empty_or_nonempty with he|hne
  · rw [← e.sum_repr' z]
    refine sum_eq_zero ?_
    intro i _
    have hz' : ⟪e i, z⟫_ℝ = 0 := by
      by_contra hne
      have hi : i ∈ T := mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [he] at hi
    rw [hz', zero_smul]
  let j := T.max' hne
  have hj : ⟪e j, z⟫_ℝ ≠ 0 := (mem_filter.mp (T.max'_mem hne)).2
  have hl : ‖x j‖ ≤ ‖z‖ := by
    apply h.2 j z hz
    intro hz'
    apply hj
    have hs : Submodule.span ℝ (x '' Set.Iio j) ≤ LinearMap.ker (innerₗ E (e j)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.mpr (ht i j hi)
    exact LinearMap.mem_ker.mp (hs hz')
  have hu : ‖z‖ < ‖x j‖ := by
    calc
      ‖z‖ = ‖∑ i, ⟪e i, z⟫_ℝ • e i‖ := by rw [e.sum_repr']
      _ ≤ ∑ _i : Fin s, ‖x j‖ / (s + 1) := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i _
        rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs]
        by_cases hi : ⟪e i, z⟫_ℝ = 0
        · rw [hi, abs_zero]; positivity
        · have hij : i ≤ j := T.le_max' i (mem_filter.mpr ⟨mem_univ _, hi⟩)
          exact (hsmall i).trans (div_le_div_of_nonneg_right (h.ordered hij) (by positivity))
      _ < ‖x j‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
        rw [div_lt_iff₀ (by positivity)]
        linarith [norm_pos_iff.mpr (x.ne_zero j)]
  exact (hl.not_gt hu).elim

private lemma box_coord (e : OrthonormalBasis (Fin s) ℝ E) (a : Fin s → ℝ)
    (ha : ∀ i, 0 ≤ a i) {z : E} (hz : z ∈ parallelepiped (fun i => a i • e i)) (i : Fin s) :
    ⟪e i, z⟫_ℝ ∈ Set.Icc 0 (a i) := by
  obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).mp hz
  simp only [inner_sum, real_inner_smul_right, e.inner_eq_ite, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact ⟨mul_nonneg (ht.1 i) (ha i), mul_le_of_le_one_left (ha i) (ht.2 i)⟩

/-- Packing the successive-minimum box, with one factor s+1 lost per axis. -/
theorem minima_volume [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (h : Greedy L x) (b : Basis (Fin s) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L)
    (f : OrthonormalBasis (Fin s) ℝ E) :
    (∏ i, ‖x i‖) ≤ |f.toBasis.det b| * ((s : ℝ) + 1)^s := by
  let e := gramSchmidtOrthonormalBasis (finrank_eq_card_basis x) x
  let a := fun i => ‖x i‖ / (s + 1)
  have ha : ∀ i, 0 ≤ a i := fun _ => by unfold a; positivity
  let v := fun i => a i • e i
  have hm : MeasurableSet (parallelepiped v) := by
    apply IsCompact.measurableSet
    unfold parallelepiped
    exact isCompact_Icc.image (by fun_prop)
  have hp : ∀ u ∈ parallelepiped v, ∀ w ∈ parallelepiped v, u - w ∈ L → u = w := by
    intro u hu w hw hmem
    apply sub_eq_zero.mp
    refine greedy_sep h e (fun i j hij => ?_) hmem ?_
    · exact gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis x) x hij
    · intro i
      rw [inner_sub_right, abs_le]
      have hu' := box_coord e a ha hu i
      have hw' := box_coord e a ha hw i
      change -a i ≤ _ ∧ _ ≤ a i
      constructor <;> linarith [hu'.1, hu'.2, hw'.1, hw'.2]
  have hvol := packed_volume b hb hm hp
  have hvolb : volume (parallelepiped b) = ENNReal.ofReal |f.toBasis.det b| := by
    rw [← f.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  have hvolv : volume (parallelepiped v) = ENNReal.ofReal (∏ i, a i) := by
    rw [← e.addHaar_eq_volume, Measure.addHaar_parallelepiped]
    change ENNReal.ofReal |e.toBasis.det (fun i => a i • e.toBasis i)| = _
    rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
      abs_of_nonneg (prod_nonneg fun i _ => ha i)]
  rw [hvolb, hvolv, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at hvol
  unfold a at hvol
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] at hvol
  exact (div_le_iff₀ (by positivity)).mp hvol

/-- Reciprocity of the two determinants in orthonormal coordinates. -/
private lemma reciprocal (f : OrthonormalBasis (Fin s) ℝ E)
    (b : Basis (Fin s) ℝ E) (hB : LinearMap.BilinForm.Nondegenerate (innerₗ E)) :
    |f.toBasis.det b| *
      |f.toBasis.det (LinearMap.BilinForm.dualBasis (innerₗ E) hB b)| = 1 := by
  let c := LinearMap.BilinForm.dualBasis (innerₗ E) hB b
  have he : c.toMatrix f.toBasis = (f.toBasis.toMatrix b).transpose := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact LinearMap.BilinForm.dualBasis_repr_apply hB b (f.toBasis j) i
  have hdet : c.det f.toBasis = f.toBasis.det b := by
    rw [Basis.det_apply, Basis.det_apply, he, Matrix.det_transpose]
  rw [← abs_mul, ← hdet, Basis.det_mul_det, Basis.det_self, abs_one]

/-- Product bound for primal and dual families attaining the successive minima. -/
theorem minima_product (hx : Greedy L x) (hy : Greedy (dual L) y) :
    (∏ i, ‖x i‖) * (∏ i, ‖y i‖) ≤ ((s : ℝ) + 1)^(2*s) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ := x.finiteDimensional_of_finite
  have hB : LinearMap.BilinForm.Nondegenerate (innerₗ E) := nondegenerate
  have hd (R : ℝ) : {z | z ∈ L ∧ ‖z‖ ≤ R}.Finite := by
    have hh := dual_discrete y hy.1 R
    rwa [dual_dual x y hx.1 hy.1 hx.ordered] at hh
  obtain ⟨b, hb, _⟩ := short_basis x hx.1 hx.ordered hd
  let f := gramSchmidtOrthonormalBasis (finrank_eq_card_basis x) x
  let c := LinearMap.BilinForm.dualBasis (innerₗ E) hB b
  have hc : Submodule.span ℤ (Set.range c) = dual L := by
    rw [← hb]
    exact (LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) hB b).symm
  refine (mul_le_mul (minima_volume hx b hb f) (minima_volume hy c hc f)
    (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, reciprocal f b hB, one_mul, two_mul, pow_add]

section construction

variable [FiniteDimensional ℝ E] (hs : finrank ℝ E = s)
    (hspan : Submodule.span ℝ (L : Set E) = ⊤) (hd : ∀ R : ℝ, {z | z ∈ L ∧ ‖z‖ ≤ R}.Finite)

omit [FiniteDimensional ℝ E] in
include hs hspan hd in
private lemma greedy_prefix (n : ℕ) (hn : n ≤ s) :
    ∃ v : Fin n → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
      ∀ i, ∀ z ∈ L, z ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖z‖ := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨v, hv, hvL, hvmin⟩ := ih (by omega)
    let U := Submodule.span ℝ (Set.range v)
    have hne : ∃ z ∈ L, z ∉ U := by
      by_contra! h
      have he : ⊤ ≤ U := hspan ▸ (Submodule.span_le.mpr h : Submodule.span ℝ (L : Set E) ≤ U)
      have hdim : finrank ℝ U = n := by
        unfold U
        rw [finrank_span_eq_card hv, Fintype.card_fin]
      have hU : U = ⊤ := top_unique he
      rw [hU, finrank_top, hs] at hdim
      omega
    obtain ⟨z, hz, hzu⟩ := hne
    let F := (hd ‖z‖).toFinset.filter fun u => u ∉ U
    have hzF : z ∈ F := mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hz, le_rfl⟩, hzu⟩
    obtain ⟨u, hu, hmin⟩ := F.exists_min_image (fun u => ‖u‖) ⟨z, hzF⟩
    obtain ⟨hu, hnu⟩ := mem_filter.mp hu
    obtain ⟨huL, huz⟩ := (Set.Finite.mem_toFinset _).mp hu
    refine ⟨Fin.snoc v u, hv.finSnoc hnu, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using huL
      | cast j => simpa using hvL j
    · intro i
      cases i using Fin.lastCases with
      | last =>
        have hI : Set.Iio (Fin.last n) = Set.range (@Fin.castSucc n) := by
          rw [Fin.range_castSucc]
          rfl
        rw [Fin.snoc_last, hI, ← Set.range_comp, Fin.snoc_comp_castSucc]
        intro w hw hwu
        rcases le_total ‖w‖ ‖z‖ with h|h
        · exact hmin _ (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hw, h⟩, hwu⟩)
        · exact huz.trans h
      | cast j =>
        rw [Fin.snoc_castSucc, ← Fin.image_castSucc_Iio, ← Set.image_comp, Fin.snoc_comp_castSucc]
        exact hvmin j

include hs hspan hd in
theorem exists_greedy : ∃ x : Basis (Fin s) ℝ E, Greedy L x := by
  obtain ⟨v, hv, hvL, hvmin⟩ := greedy_prefix hs hspan hd s le_rfl
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv, Fintype.card_fin, hs])
  let b := Basis.mk hv htop.ge
  have he : (b : Fin s → E) = v := by ext i; exact Basis.mk_apply _ _ _
  exact ⟨b, by rw [Greedy, he]; exact ⟨hvL, hvmin⟩⟩

include hs hspan hd in
/-- Starting from a full discrete lattice, choose an ordered family of
successive minima and a basis of the dual lattice. -/
theorem angular_basis :
    ∃ x β : Basis (Fin s) ℝ E, Greedy L x ∧
      Submodule.span ℤ (Set.range β) = dual L ∧
      Set.BijOn (coords β) (L : Set E) Set.univ ∧
      ∀ I : Finset (Fin s), (∏ i ∈ I, ‖x i‖ * ‖β i‖) ≤
        (s : ℝ) ^ I.card * ((s : ℝ) + 1)^(2*s) := by
  obtain ⟨x, hx⟩ := exists_greedy hs hspan hd
  obtain ⟨b, hb, _⟩ := short_basis x hx.1 hx.ordered hd
  have hB : LinearMap.BilinForm.Nondegenerate (innerₗ E) := nondegenerate
  let c := LinearMap.BilinForm.dualBasis (innerₗ E) hB b
  have hc : Submodule.span ℤ (Set.range c) = dual L := by
    rw [← hb]
    exact (LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) hB b).symm
  have hsp : Submodule.span ℝ (dual L : Set E) = ⊤ := by
    apply top_unique
    rw [← c.span_eq]
    apply Submodule.span_mono
    rw [← hc]
    exact Submodule.subset_span
  obtain ⟨y, hy⟩ := exists_greedy hs hsp (dual_discrete x hx.1)
  obtain ⟨β, hβ⟩ := angular_dual x y hx.1 hy.1 hx.ordered hy.ordered (minima_product hx hy)
  exact ⟨x, β, hx, hβ⟩

end construction

end Bukh.Rank.Dual

/-! Application to a proper box and the angular map on its image. -/

namespace Bukh.Rank.Dual
open Module Finset
open scoped InnerProductSpace Pointwise

variable {G : Type} [AddCommGroup G] {r s : ℕ} (F : Frame G r)

/-- The normalized image of the group of relations. -/
def relGroup : AddSubgroup (EuclideanSpace ℝ (Fin r)) :=
  (F.H.comap F.φ).map (Projection.coords F)

def relSpace : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  Submodule.span ℝ (relGroup F : Set _)

def relLattice : Submodule ℤ (relSpace F) :=
  (AddSubgroup.toIntSubmodule (relGroup F)).comap
    ((relSpace F).subtype.restrictScalars ℤ)

lemma rel_mem {x : relSpace F} :
    x ∈ relLattice F ↔ ∃ z ∈ F.H.comap F.φ, Projection.coords F z = x.val := Iff.rfl

lemma rel_span : Submodule.span ℝ (relLattice F : Set (relSpace F)) = ⊤ := by
  apply Submodule.map_injective_of_injective (relSpace F).subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top]
  have he : (relSpace F).subtype '' (relLattice F : Set (relSpace F)) = relGroup F := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩
  rw [he]
  rfl

lemma rel_discrete (R : ℝ) : {x | x ∈ relLattice F ∧ ‖x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := (relSpace F).subtype) ?_
    (relSpace F).subtype_injective.injOn ((Projection.coords_discrete F R).image (Projection.coords F))
  intro x hx
  obtain ⟨z, _, hz⟩ := (rel_mem F).mp hx.1
  exact ⟨z, by change ‖Projection.coords F z‖ ≤ R; rw [hz]; exact hx.2, hz⟩

lemma rel_gap {x : relSpace F} (hx : x ∈ relLattice F) (hne : x ≠ 0) : 2 < ‖x‖ := by
  obtain ⟨z, hz, he⟩ := (rel_mem F).mp hx
  have hn : z ≠ 0 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← he, h, map_zero]
    rfl
  change 2 < ‖x.val‖
  rw [← he]
  exact Projection.relation_gap F hz hn

/-- Parametrization without bounds on the integer coordinates. -/
def psi : Grid r × F.H →+ G :=
  AddMonoidHom.mk' (fun p => p.2.val + F.φ p.1) (by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, map_add]
    abel)

lemma rel_of_ker {p : Grid r × F.H} (hp : p ∈ (psi F).ker) :
    p.1 ∈ F.H.comap F.φ := by
  have h : p.2.val + F.φ p.1 = 0 := AddMonoidHom.mem_ker.mp hp
  rw [AddSubgroup.mem_comap, eq_neg_of_add_eq_zero_right h]
  exact F.H.neg_mem p.2.property

/-- The kernel of the parametrization maps bijectively onto the normalized
relations, including the unique subgroup entry of each relation. -/
theorem kernel_map :
    Set.BijOn (fun p : Grid r × F.H => Projection.coords F p.1)
      ((psi F).ker : Set _) (relGroup F : Set _) := by
  refine ⟨fun p hp => ⟨p.1, rel_of_ker F hp, rfl⟩, ?_, ?_⟩
  · intro p hp q hq he
    change Projection.coords F p.1 = Projection.coords F q.1 at he
    have he' : p.1 = q.1 := by
      by_contra hne
      have h := Projection.relation_gap F
        ((F.H.comap F.φ).sub_mem (rel_of_ker F hp) (rel_of_ker F hq)) (sub_ne_zero.mpr hne)
      rw [map_sub, he, sub_self, norm_zero] at h
      norm_num at h
    have heq : p.2.val + F.φ p.1 = q.2.val + F.φ q.1 :=
      (AddMonoidHom.mem_ker.mp hp).trans (AddMonoidHom.mem_ker.mp hq).symm
    rw [he'] at heq
    exact Prod.ext he' (Subtype.ext (add_right_cancel heq))
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hx
    refine ⟨(z, ⟨-F.φ z, F.H.neg_mem hz⟩), ?_, rfl⟩
    exact AddMonoidHom.mem_ker.mpr (neg_add_cancel _)

variable (β : Basis (Fin s) ℝ (relSpace F))

/-- Extend the angular coordinates to the full parameter space. -/
def angle : Grid r × F.H →+ (Fin s → ℝ) :=
  AddMonoidHom.mk' (fun p i => ⟪Projection.coords F p.1, (β i).val⟫_ℝ) (by
    intro p q
    ext i
    simp [inner_add_left])

variable (hβ : Submodule.span ℤ (Set.range β) = dual (relLattice F))

include hβ in
lemma angle_integral {p : Grid r × F.H} (hp : p ∈ (psi F).ker) (i : Fin s) :
    ∃ n : ℤ, (n : ℝ) = angle F β p i := by
  have ht : Projection.coords F p.1 ∈ relGroup F := (kernel_map F).1 hp
  let x : relSpace F := ⟨_, Submodule.subset_span ht⟩
  exact ⟨coords β x i, coords_spec β hβ (show x ∈ relLattice F from ht) i⟩

include hβ in
/-- The circle coordinates descend to the image of ψ. -/
theorem character :
    ∃ χ : (psi F).range →+ (Fin s → AddCircle (1 : ℝ)), ∀ p i,
      χ ((psi F).rangeRestrict p) i = (angle F β p i : AddCircle (1 : ℝ)) := by
  let g : Grid r × F.H →+ (Fin s → AddCircle (1 : ℝ)) := AddMonoidHom.mk'
    (fun p i => (angle F β p i : AddCircle (1 : ℝ))) (by
      intro p q
      ext i
      rw [map_add, Pi.add_apply, Pi.add_apply, AddCircle.coe_add])
  have hk : (psi F).rangeRestrict.ker ≤ g.ker := by
    rw [AddMonoidHom.ker_rangeRestrict]
    intro p hp
    rw [AddMonoidHom.mem_ker]
    ext i
    obtain ⟨n, hn⟩ := angle_integral F β hβ hp i
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by rw [zsmul_eq_mul, mul_one, hn]⟩
  refine ⟨(psi F).rangeRestrict.liftOfSurjective (psi F).rangeRestrict_surjective ⟨g, hk⟩, ?_⟩
  intro p i
  rw [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

include hβ in
/-- Every integer angular shift occurs exactly once among kernel translates. -/
theorem angle_shifts
    (hb : Set.BijOn (coords β) (relLattice F : Set (relSpace F)) Set.univ) (a : Grid s) :
    ∃! p : Grid r × F.H, p ∈ (psi F).ker ∧ ∀ i, angle F β p i = a i := by
  obtain ⟨x, hx, hxa⟩ := hb.2.2 (Set.mem_univ a)
  obtain ⟨p, hp, he⟩ := (kernel_map F).2.2 (show x.val ∈ relGroup F from hx)
  change Projection.coords F p.1 = x.val at he
  refine ⟨p, ⟨hp, ?_⟩, ?_⟩
  · intro i
    change ⟪Projection.coords F p.1, (β i).val⟫_ℝ = _
    rw [he, ← hxa, coords_spec β hβ hx]
    rfl
  · rintro q ⟨hq, hqa⟩
    have ht : Projection.coords F q.1 ∈ relGroup F := (kernel_map F).1 hq
    let y : relSpace F := ⟨_, Submodule.subset_span ht⟩
    have hya : coords β y = a := by
      ext i
      change ⌊angle F β q i⌋ = a i
      rw [hqa, Int.floor_intCast]
    have hyx := hb.2.1 (show y ∈ relLattice F from ht) hx (hya.trans hxa.symm)
    exact (kernel_map F).2.1 hq hp ((congrArg Subtype.val hyx).trans he.symm)

include hβ in
/-- Two windows of angular side at most 1/8 have a sum on which ψ is injective. -/
theorem window_injective
    (hb : Set.BijOn (coords β) (relLattice F : Set (relSpace F)) Set.univ)
    {B C : Finset (Grid r × F.H)}
    (hB : ∀ p ∈ B, ∀ q ∈ B, ∀ i, |angle F β p i - angle F β q i| ≤ 1/8)
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ i, |angle F β p i - angle F β q i| ≤ 1/8) :
    ∀ p ∈ B, ∀ q ∈ C, ∀ u ∈ B, ∀ v ∈ C, psi F (p+q) = psi F (u+v) → p+q = u+v := by
  intro p hp q hq u hu v hv he
  let z := p+q-(u+v)
  have hz : z ∈ (psi F).ker := AddMonoidHom.mem_ker.mpr (by unfold z; rw [map_sub, he, sub_self])
  have hzero : ∀ i, angle F β z i = ((0 : Grid s) i : ℝ) := by
    intro i
    obtain ⟨n, hn⟩ := angle_integral F β hβ hz i
    have ha : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
      obtain ⟨hl₁, hr₁⟩ := abs_le.mp (hB p hp u hu i)
      obtain ⟨hl₂, hr₂⟩ := abs_le.mp (hC q hq v hv i)
      rw [hn]
      simp only [z, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
      constructor <;> linarith
    have hn' : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast ha
    rw [← hn]
    exact_mod_cast (show n = 0 by omega)
  exact sub_eq_zero.mp ((angle_shifts F β hβ hb 0).unique ⟨hz, hzero⟩
    ⟨(psi F).ker.zero_mem, by simp⟩)

include hβ in
/-- Sumset estimate for a pair of windows. The target may be any finite set
containing the images of the sums of the two lifts. -/
theorem window_sum [Fintype F.H] [DecidableEq F.H]
    (hb : Set.BijOn (coords β) (relLattice F : Set (relSpace F)) Set.univ)
    {axes : List (Fin r)} (ha : ∀ i, i ∈ axes) {B C : Finset (Grid r × F.H)}
    (hB : ∀ p ∈ B, ∀ q ∈ B, ∀ i, |angle F β p i - angle F β q i| ≤ 1/8)
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ i, |angle F β p i - angle F β q i| ≤ 1/8)
    {Y : Finset G} (hY : ∀ p ∈ B, ∀ q ∈ C, psi F (p+q) ∈ Y) :
    min (expansionWeight axes B) (expansionWeight axes C) ≤ Y.card := by
  refine (exact_weight ha B C).trans (card_le_card_of_injOn (psi F) ?_ ?_)
  · intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hz
    exact hY p hp q hq
  · intro z hz w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
    exact window_injective F β hβ hb hB hC p hp q hq u hu v hv

/-- The old parameter box has the claimed angular coordinate widths. -/
theorem angle_width {p q : Grid r × F.H}
    (hp : ∀ i, (p.1 i).natAbs ≤ F.l i) (hq : ∀ i, (q.1 i).natAbs ≤ F.l i) (i : Fin s) :
    |angle F β p i - angle F β q i| ≤ width r (β i) :=
  range_width (β i).val (Projection.coords_le F hp) (Projection.coords_le F hq)

/-- Dual coordinates and both angular size estimates for the relation
group of an actual proper box. The rank of the relation lattice can be zero. -/
theorem frame_basis (hr : 1 ≤ r) :
    ∃ (s : ℕ) (x β : Basis (Fin s) ℝ (relSpace F)), s ≤ r ∧
      Greedy (relLattice F) x ∧ (∀ i, 2 < ‖x i‖) ∧
      Submodule.span ℤ (Set.range β) = dual (relLattice F) ∧
      Set.BijOn (coords β) (relLattice F : Set (relSpace F)) Set.univ ∧
      (∀ I : Finset (Fin s), (∏ i ∈ I, ‖x i‖ * ‖β i‖) ≤
        (s : ℝ) ^ I.card * ((s : ℝ) + 1)^(2*s)) ∧
      (∀ I : Finset (Fin s), (∏ i ∈ I, window r (β i) * ‖x i‖) ≤
        (4 * Real.sqrt r * s) ^ I.card * ((s : ℝ) + 1)^(2*s)) ∧
      (∏ i, window r (β i)) ≤ (16 * Real.sqrt r * (s + 1)) ^ s *
        ((s : ℝ) + 1)^(2*s) * ∏ i, delta r (β i) := by
  let s := finrank ℝ (relSpace F)
  have hs : s ≤ r := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using (relSpace F).finrank_le
  obtain ⟨x, b, hx, hb, hc, hd⟩ :=
    angular_basis (s := s) rfl (rel_span F) (rel_discrete F)
  have hgap : ∀ i, 2 < ‖x i‖ := fun i => rel_gap F (hx.1 i) (x.ne_zero i)
  exact ⟨s, x, b, hs, hx, hgap, hb, hc, hd, angular_size x b hr (fun i => (hgap i).le) hd⟩

end Bukh.Rank.Dual
