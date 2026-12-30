import Research.Companion
import Research.ProjectionSize

/-!
Combine projection with the inner-box lemma. A cluster witness supplies
nearby lifts, without choosing a new subgroup, properness radius, lattice
basis, box or cover of the ambient set.
-/
noncomputable section
namespace Bukh.Rank
open Finset Module Real Projection Prefix
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] {r c q : ℕ} {A T P : Finset G}
  {K ε C D w z δ : ℝ}

def boxFactor (r : ℕ) := (24*(r+1))^r

theorem project_box (F : Frame G r)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (hflag : Flag (F.H.comap F.φ) (coords F) (2*√r) V c) :
    ∃ (S Q : Finset G) (d : ℕ), ProperBox Q d 1 ∧ d + finrank ℝ V ≤ r ∧
      S.card ≤ boxFactor r ∧ Q.card ≤ c * (projectionFactor r * (F.box F.l).card) ∧
      Covers (F.box F.l) S Q ∧
      ∀ b ∈ F.H, ∀ x : Grid r, ‖project (coords F) V x‖ ≤ √r →
        ∃ t ∈ S, ∃ y ∈ Q, b + F.φ x = t + y := by
  obtain ⟨n,B,v,H,hf,ψ,hn,hB,hsize,hi,hproj⟩ := project_grid_ball F hflag
  let U : Inner.Body (Grid n) (EuclideanSpace ℝ (Fin r)) := {
    u := v
    region := Metric.closedBall 0 (√r)
    convex := convex_closedBall _ _
    zero := Metric.mem_closedBall_self (sqrt_nonneg _)
    symm := by intro x hx; simpa using hx
    points := B
    mem := fun x => by simpa using hB x
  }
  obtain ⟨S,d,F',_,hsub,hp,hcov,hd,hs⟩ :=
    inner_box U ψ H hf (progression hf ψ B) (progression_mem hf ψ B) hi
  simp only [Grid,Module.finrank_pi,Fintype.card_fin] at hd hs
  have hball (b : G) (hb : b ∈ F.H) (x : Grid r) (hx : ‖project (coords F) V x‖ ≤ √r) :
      ∃ t ∈ S, ∃ y ∈ F'.box F'.l, b + F.φ x = t + y :=
    hcov _ ((progression_mem hf ψ B _).mpr (hproj b hb x hx))
  refine ⟨S,_,d,hp,by omega,hs.trans ?_,
    (card_le_card hsub).trans ((progression_card hf ψ B).trans hsize),?_,hball⟩
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 24 (by omega : n+1 ≤ r+1)) n).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  · intro a ha
    obtain ⟨b,hb,x,hx,rfl⟩ := F.mem_box.mp ha
    exact hball b hb x ((Vᗮ.norm_starProjection_apply_le _).trans (coords_le F hx))

/-- One prefix of the second list. The flag specifies the relations and
bounds the product of their rounded heights by c. Each point in B has a
lift within projected distance √r of a centre in M. -/
def Cluster (A T P : Finset G) (r q : ℕ) (w z δ : ℝ) : Prop :=
  ∃ (F : Frame G r) (V : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (c : ℕ)
    (B M : Finset G), P = F.box F.l ∧ q ≤ finrank ℝ V ∧
    Flag (F.H.comap F.φ) (coords F) (2*√r) V c ∧ B.Nonempty ∧ B ⊆ A ∧
    (∀ x ∈ B, ∃ t ∈ M, ∃ b ∈ F.H, ∃ y : Grid r,
      ‖project (coords F) V y‖ ≤ √r ∧ x = t + (b + F.φ y)) ∧
    log ((c:ℝ) * projectionFactor r) ≤ w + δ ∧
    log ((M.card:ℝ) * boxFactor r) + log A.card - log B.card ≤ log T.card - z + δ

theorem cluster_mass (h : Cluster A T P r q w z δ) : ClusterMass A T P r q w z δ := by
  obtain ⟨F,V,c,B,M,rfl,hq,hflag,hb,hba,hmem,hlen,hcnt⟩ := h
  obtain ⟨S,Q,d,hp,hd,hs,hsize,_,hball⟩ := project_box F hflag
  have hcov : Covers B (M+S) Q := by
    intro x hx
    obtain ⟨t,ht,b,hb',y,hy,rfl⟩ := hmem x hx
    obtain ⟨s,hs',a,ha,he⟩ := hball b hb' y hy
    exact ⟨t+s,add_mem_add ht hs',a,ha,by rw [he,add_assoc]⟩
  obtain ⟨hms,hQ⟩ := card_pos_of_cover hb hcov
  refine ⟨B,M+S,Q,d,hb,hba,hcov,hp,by omega,?_,?_⟩
  · have hbnd : (Q.card:ℝ) ≤ (c:ℝ)*projectionFactor r*(F.box F.l).card := by
      rw [mul_assoc]
      exact_mod_cast hsize
    have ha := pos_of_mul_pos_left (hQ.trans_le hbnd) (by positivity)
    have hb' := pos_of_mul_pos_right (hQ.trans_le hbnd) (by positivity)
    have hl := log_le_log hQ hbnd
    rw [log_mul ha.ne' hb'.ne'] at hl
    linarith
  · have ht := log_le_log hms (show ((M+S).card:ℝ) ≤ (M.card:ℝ) * boxFactor r by
      exact_mod_cast card_add_le.trans (Nat.mul_le_mul_left M.card hs))
    linarith
end Bukh.Rank
