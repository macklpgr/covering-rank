import Research.Clusters
import Research.TailCover

/-! Project a family of whole pieces once their lifts have been put in
a common window on the remaining coordinates. Use real input points as
centres so the projected differences still come from integer parameters. -/

noncomputable section
namespace Bukh.Rank.Dual
open Finset Module InnerProductSpace Real
open scoped InnerProductSpace

variable {G : Type} [AddCommGroup G] {s r d q : ℕ} {A T B : Finset G} {w v δ : ℝ}

/-- No covering or projection hypothesis. The data are the lifted points,
bounds on the suffix coordinates, and the two scalar cost inequalities. -/
theorem cluster_of_lifts (F : Frame G r) (hr : 1 ≤ r) (hq : q ≤ s)
    (x β : Basis (Fin s) ℝ (relSpace F)) (e : OrthonormalBasis (Fin d) ℝ (relSpace F)ᗮ)
    (hx : Greedy (relLattice F) x)
    (hβ : Submodule.span ℤ (Set.range β) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s)) (hs : s + d ≤ r)
    (hb : B.Nonempty) (ha : B ⊆ A) (g : G) (y : G → Grid r) (z : G → relSpace F)
    (u : G → (relSpace F)ᗮ) (p : EuclideanSpace ℝ (Fin r))
    (hl : ∀ a ∈ B, a - g - F.φ (y a) ∈ F.H)
    (hy : ∀ a ∈ B, Projection.coords F (y a) = p + (z a).val + (u a).val)
    (hh : ∀ a ∈ B, ∀ i : Fin s, q ≤ i.val → |⟪z a, β i⟫_ℝ| ≤ 4 * √r * ‖β i‖)
    (hu : ∀ a ∈ B, ∀ i, |⟪e i, u a⟫_ℝ| ≤ 4 * √r)
    (hc : log ((rounded β (initial s q) : ℝ) * Projection.projectionFactor r) ≤ w + δ)
    (hm : log ((11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) *
      (8*((r:ℝ)+1)+1)^d * boxFactor r) + log A.card - log B.card ≤ log T.card - v + δ) :
    Cluster A T (F.box F.l) r q w v δ := by
  obtain ⟨h₁,h₂⟩ := prefix_flag F β hr (primal_mem F β x hx hβ) q hq
  obtain ⟨M,hsub,hcard,hcov⟩ := grid_cluster_cover F β e B y z u p hy x hx.1 hβ hd hs hh hu
  refine ⟨F,_,_,B,M,rfl,h₁.ge,h₂,hb,ha,?_,hc,?_⟩
  · intro a h
    obtain ⟨t,ht,hxy⟩ := hcov a h
    refine ⟨t,ht,_,F.H.sub_mem (hl a h) (hl t (hsub ht)),y a - y t,hxy,?_⟩
    rw [map_sub]
    abel
  · obtain ⟨a,ha'⟩ := hb
    obtain ⟨t,ht,_⟩ := hcov a ha'
    have hp : 0 < (M.card : ℝ) := by exact_mod_cast card_pos.mpr (show M.Nonempty from ⟨t,ht⟩)
    have hc' : 0 < (boxFactor r : ℝ) := by unfold boxFactor; positivity
    have hlog := log_le_log (mul_pos hp hc') (mul_le_mul_of_nonneg_right hcard hc'.le)
    linarith only [hlog,hm]

end Bukh.Rank.Dual
