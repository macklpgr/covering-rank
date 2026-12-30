import Research.Expansion

/-!
Finite summation over the cosets and height levels of moving windows.
The input and output partitions may differ. Each cell carries its measure
and a coset label. Heights are integers, with level `k` meaning height
strictly greater than `k`.
-/
noncomputable section
namespace Bukh.Rank.Layers
open Finset Real
open scoped Classical Pointwise

variable {C ι κ : Type}

def mass (μ : ι → ℝ) (U : Finset ι) : ℝ := ∑ x ∈ U, μ x

/-- The cells in coset `a` above height `k`. -/
def layer (U : Finset ι) (c : ι → C) (W : ι → ℕ) (a : C) (k : ℕ) : Finset ι :=
  (U.filter fun x => k < W x).filter fun x => c x = a

/-- The relation `hit x x' y` records that the shifted sum of the two
input cells meets the output cell. The union counts overlaps just once. -/
def sumCells (V : Finset κ) (hit : ι → ι → κ → Prop) (E F : Finset ι) : Finset κ :=
  V.filter fun y => ∃ x ∈ E, ∃ x' ∈ F, hit x x' y

variable {U : Finset ι} {V : Finset κ} {μ : ι → ℝ} {ν : κ → ℝ}
variable {I J : Finset C} {c : ι → C} {d : κ → C} {W : ι → ℕ} {M : κ → ℕ}
variable {hit : ι → ι → κ → Prop} {L : ℝ}

/-- Each input contributes its mass once for every level below its height. -/
theorem sum_layers (μ : ι → ℝ) (hc : ∀ x ∈ U, c x ∈ I)
    {n : ℕ} (hn : ∀ x ∈ U, W x ≤ n) :
    ∑ k ∈ range n, ∑ a ∈ I, mass μ (layer U c W a k) = ∑ x ∈ U, μ x * W x := by
  have he (k : ℕ) : ∑ a ∈ I, mass μ (layer U c W a k) =
      ∑ x ∈ U, if k < W x then μ x else 0 := by
    unfold mass layer
    rw [sum_fiberwise_of_maps_to (fun x hx => hc x (mem_filter.mp hx).1), sum_filter]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  have hr : (range n).filter (fun k => k < W x) = range (W x) := by
    ext k
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (hn x hx), h⟩⟩
  rw [← sum_filter, hr, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The local geometric input is the angular inequality on pairs of
superlevel sets in the same layer. -/
def PairExpansion (I : Finset C) (U : Finset ι) (V : Finset κ)
    (μ : ι → ℝ) (ν : κ → ℝ) (c : ι → C) (hit : ι → ι → κ → Prop)
    (W : ι → ℕ) (L : ℝ) : Prop :=
  ∀ k : ℕ, ∀ a ∈ I, ∀ b ∈ I,
    let E := layer U c W a k
    let F := layer U c W b k
    L * min (mass μ E) (mass μ F) ≤ mass ν (sumCells V hit E F)

variable [AddCommGroup C]

/-- At each level pair a largest input coset with all the others.
Cancellation makes the resulting output cosets distinct. -/
theorem one_layer (hν : ∀ y ∈ V, 0 ≤ ν y) (hIJ : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ J)
    (hloc : ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ V, hit x x' y →
      d y = c x + c x' ∧ min (W x) (W x') ≤ M y)
    (hp : PairExpansion I U V μ ν c hit W L) (k : ℕ) :
    L * (∑ a ∈ I, mass μ (layer U c W a k)) ≤ ∑ b ∈ J, mass ν (layer V d M b k) := by
  have hv (b : C) : 0 ≤ mass ν (layer V d M b k) :=
    sum_nonneg fun y hy => hν y (mem_filter.mp (mem_filter.mp hy).1).1
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [sum_empty, mul_zero]
    exact sum_nonneg (fun b _ => hv b)
  obtain ⟨a,ha,hmax⟩ := I.exists_max_image (fun b => mass μ (layer U c W b k)) hI
  have hj : I.image (fun b => a + b) ⊆ J := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact hIJ a ha b hb
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj (fun b _ _ => hv b))
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he)]
  refine sum_le_sum ?_
  intro b hb
  have h := hp k a ha b hb
  dsimp only at h
  rw [min_eq_right (hmax b hb)] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun y hy _ => hν y (mem_filter.mp (mem_filter.mp hy).1).1))
  intro y hy
  obtain ⟨hy, x,hx, x',hx', hh⟩ := mem_filter.mp hy
  obtain ⟨hx, hxa⟩ := mem_filter.mp hx
  obtain ⟨hx', hxb⟩ := mem_filter.mp hx'
  obtain ⟨hu,hk⟩ := mem_filter.mp hx
  obtain ⟨hu',hk'⟩ := mem_filter.mp hx'
  obtain ⟨hd,hM⟩ := hloc x hu x' hu' y hy hh
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,(lt_min hk hk').trans_le hM⟩,
    hd.trans (congrArg₂ (· + ·) hxa hxb)⟩

/-- Pass from local dominance and pairwise angular expansion to the
integrated inequality. No common height cutoff is required as input. -/
theorem total_mass (hc : ∀ x ∈ U, c x ∈ I) (hd : ∀ y ∈ V, d y ∈ J)
    (hν : ∀ y ∈ V, 0 ≤ ν y) (hIJ : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ J)
    (hloc : ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ V, hit x x' y →
      d y = c x + c x' ∧ min (W x) (W x') ≤ M y)
    (hp : PairExpansion I U V μ ν c hit W L) :
    L * (∑ x ∈ U, μ x * W x) ≤ ∑ y ∈ V, ν y * M y := by
  let n := max (U.sup W) (V.sup M)
  have hu (x : ι) (hx : x ∈ U) : W x ≤ n := le_max_of_le_left (le_sup hx)
  have hv (y : κ) (hy : y ∈ V) : M y ≤ n := le_max_of_le_right (le_sup hy)
  rw [← sum_layers μ hc hu, ← sum_layers ν hd hv, mul_sum]
  exact sum_le_sum fun k _ => one_layer hν hIJ hloc hp k


private lemma angular_loss {ε θ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hθ : θ ≤ ε / 32) :
    1 ≤ (1 + ε / 16) * exp (-θ) := by
  have hp : 0 < 1 + ε / 16 := by positivity
  have hi : (1 + ε / 16)⁻¹ ≤ 1 - ε / 32 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _), ← le_log_iff_exp_le hp]
  linarith

/-- The normalized upper bound used for the excess. The local count
assumes the lifted sums fit injectively in the doubled window. The common
angular loss in the paper is `θ = 4sη`. -/
theorem expansion_bound {H : Type} [AddCommGroup H] [Fintype H]
    {r t : ℕ} {axes : List (Fin r)} {B : ι → Finset (Grid r × H)} {K ε θ N : ℝ}
    (ha : ∀ i, i ∈ axes) (ht : t ≤ r) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hθ : θ ≤ ε / 32)
    (hc : ∀ x ∈ U, c x ∈ I) (hd : ∀ y ∈ V, d y ∈ J)
    (hμ : ∀ x ∈ U, 0 ≤ μ x) (hν : ∀ y ∈ V, 0 ≤ ν y)
    (hIJ : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ J)
    (hsum : ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ V, hit x x' y →
      d y = c x + c x' ∧ (B x + B x').card ≤ M y)
    (hp : PairExpansion I U V μ ν c hit (fun x => expansionWeight axes (B x))
      (2^(r-t) * exp (-θ)))
    (hM : (∑ y ∈ V, ν y * M y) ≤ 2^r * (K * N)) :
    (∑ x ∈ U, μ x * expansionWeight axes (B x)) ≤ 2^t * ((1 + ε / 16) * K * N) := by
  have h := total_mass hc hd hν hIJ (M := M) (by
    intro x hx x' hx' y hy hxy
    obtain ⟨he,hb⟩ := hsum x hx x' hx' y hy hxy
    exact ⟨he, (exact_weight ha (B x) (B x')).trans hb⟩) hp
  let W₀ := ∑ x ∈ U, μ x * expansionWeight axes (B x)
  have hw : 0 ≤ W₀ := sum_nonneg (fun x hx => mul_nonneg (hμ x hx) (Nat.cast_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (h.trans hM) (show 0 ≤ 1 + ε / 16 by positivity)
  rw [show (2:ℝ)^r = 2^(r-t) * 2^t by rw [← pow_add, Nat.sub_add_cancel ht]] at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(r-t))
  calc
    (2:ℝ)^(r-t) * W₀ ≤ 2^(r-t) * ((1 + ε / 16) * exp (-θ) * W₀) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw (angular_loss hε hε' hθ)) (by positivity)
    _ = (1 + ε / 16) * (2^(r-t) * exp (-θ) * W₀) := by ring
    _ ≤ _ := hh.trans_eq (by ring)

end Bukh.Rank.Layers
