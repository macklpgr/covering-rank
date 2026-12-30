import Research.Rectified
import Research.Clusters
import Research.Positions

/-! The remaining analytic estimates separated from the checked finite
reductions. In a finite partition of window space, each cell is weighted
by its measure divided by the volume of one window. -/
noncomputable section
namespace Bukh.Rank
open Finset Real Prefix
open scoped Pointwise Classical

variable {G : Type} [AddCommGroup G] {A T P : Finset G} {r e : ℕ} {K ε R C D : ℝ}

/-- Recover the excess from the two compression inequalities. -/
lemma excess {d i t : ℕ} {N W : ℝ} (hn : 0 < N)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (h₁ : (2:ℝ)^(d-i) * ((1-ε/16)*N) ≤ W)
    (h₂ : W ≤ 2^t * ((1+ε/16) * K * N)) :
    d-target K ε ≤ i+t := by
  by_cases hd : d-i ≤ t
  · omega
  have hc : d-i = (d-i-t)+t := by omega
  rw [hc,pow_add,mul_comm _ ((2:ℝ)^t),mul_assoc] at h₁
  have hu := le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)
  rw [← mul_assoc] at hu
  have hv := le_of_mul_le_mul_right hu hn
  have h : (2:ℝ)^(d-i-t) * (1-ε/8) ≤ K := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+ε/16)
    rw [mul_assoc,mul_comm K]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (1-ε/8)*(1+ε/16) ≤ 1-ε/16)
      (by positivity)).trans hv
  have := rank_of_expansion hε hε' h
  omega

/-- Analytic input for a single box. The continuous space may be partitioned
into finitely many cells since the original window data are piecewise constant.
The last two clauses are the projected-fibre and cluster requirements. -/
def CellEstimates (A T P : Finset G) (r : ℕ) (K ε R : ℝ) : Prop :=
  ∃ (F : Frame G r) (_ : Fintype F.H) (Ω : Type) (U : Finset Ω) (μ : Ω → ℝ)
    (g : Ω → G) (B : Ω → Finset (Grid r × F.H)) (axes : List (Fin r))
    (b : OrderData) (t : ℕ) (δ : ℝ),
    (∀ i, i ∈ axes) ∧ (∀ u ∈ U, 0 ≤ μ u) ∧
    0 ≤ δ ∧ 3*δ + 2*(log K + r*log 6) ≤ R ∧
    part b.z b.n = t ∧
    P = F.box F.l ∧ InputMass A F U μ g B ε ∧ OutputMass A F U μ g B axes t ε ∧
    (∀ I : Finset (Fin r), (∀ first last : List (Fin r), first ++ last = axes →
      ∀ J ⊆ I, ε * A.card / (32*2^r) ≤ ∑ u ∈ U, μ u * projectedCount first J (B u)) →
      ∃ a : OrderData, part a.z a.n = I.card ∧
        ∀ q, 0 < q → q ≤ a.n → AxisMass A T P r q (part a.c q) (seen a.c a.z q) δ) ∧
    (∀ q, 0 < q → q ≤ b.n → Cluster A T P r q (part b.c q) (seen b.c b.z q) δ)

theorem windows_of_cells (ha : A.Nonempty) (hK : doubling A ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : CellEstimates A T P r K ε R) :
    Windows A T P r (r-target K ε) K R := by
  obtain ⟨F,inst,Ω,U,μ,g,B,axes,b,t,δ,haxes,hμ,hδ,hR,ht,_,hin,hout,hf,hc⟩ := h
  have hlo := input_mass hμ hin
  have hhi := output_mass ha hK hε hε' haxes hμ hout
  have hA : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  let x : ℝ := ε * A.card / (32*2^r)
  have hx : (2:ℝ)^r * x = ε/32 * A.card := by
    unfold x
    field_simp
  have hxp : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ (1-ε/32) * A.card := by
    calc
      x ≤ (2:ℝ)^r * x := le_mul_of_one_le_left hxp (one_le_pow₀ (by norm_num))
      _ = _ := hx
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA.le
  obtain ⟨I,hI,hproj⟩ := prefix_weight U μ B haxes hμ hxp (hx'.trans hlo)
  obtain ⟨a,ha',hf'⟩ := hf I hproj
  refine ⟨δ,a,b,hδ,hR,?_,hf',fun q hq hn => cluster_mass (hc q hq hn)⟩
  rw [ha',ht]
  have hh := excess (i:=I.card) (d:=r) hA hε hε' (le_trans
    (mul_le_mul_of_nonneg_left (show (1-ε/16)*A.card ≤
      (∑ u ∈ U, μ u * (B u).card) - 2^r*x by rw [hx]; linarith only [hlo])
      (by positivity)) hI) hhi
  exact_mod_cast hh

/-- The precise outstanding estimates, only at the ranks and costs visited
by the bounded iteration. -/
def MovingWindows (C D : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
  ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 →
  ∀ h : ℕ, (h:ℝ) ≤ kappa K →
  let j := target K ε
  let R := C * scaleR K ε
  ∀ (T P : Finset G) (r : ℕ), Covers A T P → ProperBox P r 1 →
    h < r-j → ((r-j:ℕ):ℝ) ≤ D * kappa K →
    Cost A T P ≤ cap R (rate C (factor K h)) → CellEstimates A T P r K ε R

/-- Conditional on the proper convex cover and moving-window estimates.
The rank, size, properness and translate count have the full quantifiers
of Theorem 1. -/
theorem rank_of_cells (hd : 2 ≤ D) (hc : 100*D^2 ≤ C)
    (cover : ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ K : ℝ, 2 ≤ K → doubling A ≤ K → CompanionCover A K D)
    (windows : MovingWindows C D) : RankBound := by
  apply rank_of_windows (C:=C) (by nlinarith) hd (by nlinarith)
  · intro G inst A ha K ε hk hK hε hε'
    exact start_of_companion ha hk hε hε' hd hc (cover G A ha K hk hK)
  · intro G inst A ha K ε hk hK hε hε' h hh T P r hc' hp he he' hcost
    exact windows_of_cells ha hK hε hε'
      (windows G A ha K ε hk hK hε hε' h hh T P r hc' hp he he' hcost)

end Bukh.Rank
