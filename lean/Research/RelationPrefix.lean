import Research.StripCount
import Research.PieceMass
import Research.WindowSize
import Research.ClusterLift
import Research.RelationCost

/-! All prefixes of the relation list use the same angular marks.
For each prefix we may choose a different fibre of positions. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Module Real Prefix Bukh.Rank.Dual
open scoped Classical

variable {G C : Type} [AddCommGroup G] {r s d m e : ℕ} {K ε : ℝ}
    {A T : Finset G} {F : Frame G r} {S : G → Finset (Grid r × F.H)}
    {U : Finset (C × Grid r)} {B : C × Grid r → Finset (Grid r × F.H)}
    {g : C → G} {L : Fin r → ℕ}

/-- The second list, including the case of a trivial relation lattice. -/
theorem relation_prefixes
    (ha : A.Nonempty) (hs : Pieces A T F ε S)
    (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : 1 ≤ r) (hr' : (r:ℝ) ≤ 10^33 * kappa K) (hsd : s+d ≤ r)
    (x β : Basis (Fin s) ℝ (relSpace F))
    (u : OrthonormalBasis (Fin d) ℝ (relSpace F)ᗮ)
    (ι : Fin s ⊕ Fin d ≃ Fin r)
    (hx : Greedy (relLattice F) x) (hgap : ∀ i, 2 < ‖x i‖)
    (hβ : Submodule.span ℤ (Set.range β) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s))
    (hw : ∀ J : Finset (Fin s), (∏ i ∈ J, window r (β i) * ‖x i‖) ≤
      (4 * √r * s) ^ J.card * ((s:ℝ)+1)^(2*s))
    (hm : 0 < m) (he : 0 < e) (hgrid : (m:ℝ)*(ε/(256*r)) ≤ e)
    (H : Layout (psi F) (meshCoord F β u ι m) g (circles ι) m L
      (fun i => 2*(m:ℝ)*spanSize F β ι i) U S T B)
    (J : Finset (Fin r)) (hJ : J ⊆ circles ι)
    (hf : ∀ first last : List (Fin r), first ++ last = List.ofFn (arc ι) →
      ∃ (c : C) (z : Grid r) (E : Finset (Grid r)), E.Nonempty ∧
        (∀ x ∈ E, (c,x) ∈ U ∧ ∀ i ∉ first, x i = z i) ∧
        e ^ (J ∩ first.toFinset).card ≤
          (E.image (Compression.project (J ∩ first.toFinset))).card) :
    ∃ b : OrderData, part b.z b.n = J.card ∧
      ∀ q, 0 < q → q ≤ b.n →
        Cluster A T (F.box F.l) r q (part b.c q) (seen b.c b.z q) (10^64 * scaleR K ε) := by
  obtain ⟨N,rfl⟩ := pull_marks (ι:=ι) hJ
  have hpos (i) : 0 < ‖x i‖ := by linarith [hgap i]
  obtain ⟨b,hb,hcard,hlist⟩ := order_of_monotone (fun i => log ‖x i‖) N
    (fun i _ hij => log_le_log (hpos i) (hx.ordered hij))
    (fun i => log_nonneg (by linarith [hgap i]))
  refine ⟨b,by rw [card_image_of_injective _ (arc_injective ι)]; exact hcard,?_⟩
  intro q _ hq
  rw [hb] at hq
  obtain ⟨hw',hv⟩ := hlist q hq
  rw [hw',hv]
  have hsr : s ≤ r := by omega
  obtain ⟨M,c,p₀,hm',hsub,hcnt,hl⟩ := strip_count H ι N
    (fun i => ‖x i‖) (fun i => window r (β i)) hpos hw (by simp [arc])
    he hε hε' hgrid hr hsr hf q
  obtain ⟨hY,hcost⟩ := many_pieces ha hε hs hm' hsub (fun _ ht => (hl _ ht).1) hpos hcnt
  refine cluster_lift F hr hq x β u ι m hm hx hβ hd hsd hY (sub_union hs hsub)
    (g c) p₀ ?_ ?_ (cluster_cost hk hε hε' hr hr' hsd hcost)
  · intro a ha'
    obtain ⟨t,ht,ha''⟩ := mem_biUnion.mp ha'
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ha''
    obtain ⟨p,hp,hl',hr''⟩ := (hl _ ht).2 b hb'
    refine ⟨p,hp,fun i hi => (hl' i hi).trans ?_,fun i => ?_⟩
    · exact mul_le_mul_of_nonneg_left (spanSize_bound F β ι i) (by positivity)
    · simpa only [spanSize_right] using hr'' i
  · apply projection_cost hk hε hε' hr' hsr
    rw [exp_sum]
    simpa only [exp_log (hpos _)] using rounded_bound x β hx.1 hgap hβ hd (initial s q)

end Bukh.Rank.Moving
