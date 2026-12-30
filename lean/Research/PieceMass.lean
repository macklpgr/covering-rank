import Research.Pieces
import Research.MeshBounds

/-! From a large collection of surviving pieces to the logarithmic
density saving. The disjointness here is in the original group. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] {r s : ℕ} {A T M : Finset G} {ε : ℝ}
    {F : Frame G r} {S : G → Finset (Grid r × F.H)}

def unionPieces (F : Frame G r) (S : G → Finset (Grid r × F.H)) (M : Finset G) :=
  M.biUnion fun t => (S t).image (fun p => t + Dual.psi F p)

lemma sub_union (hs : Pieces A T F ε S) (hM : M ⊆ T) : unionPieces F S M ⊆ A := by
  intro x hx
  obtain ⟨t,ht,hx'⟩ := mem_biUnion.mp hx
  exact hs.subset _ (hM ht) hx'

lemma many_pieces (ha : A.Nonempty) (hε : 0 < ε) (hs : Pieces A T F ε S)
    (hm : M.Nonempty) (hM : M ⊆ T) (hne : ∀ t ∈ M, (S t).Nonempty)
    {μ : Fin s → ℝ} {N : Finset (Fin s)} (hμ : ∀ i, 0 < μ i)
    (hcnt : (∏ i ∈ N, μ i) ≤ M.card * (4096*((r:ℝ)+1)^5/ε)^r) :
    (unionPieces F S M).Nonempty ∧
    log A.card - log (unionPieces F S M).card ≤ log T.card - (∑ i ∈ N, log (μ i)) +
      log ((4096*((r:ℝ)+1)^5/ε)^r) + log (32/ε) := by
  let Y := unionPieces F S M
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hmp : 0 < (M.card:ℝ) := by exact_mod_cast card_pos.mpr hm
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (hm.mono hM)
  have hY : (M.card:ℝ) * (ε*A.card/(32*T.card)) ≤ Y.card := by
    unfold Y unionPieces
    rw [card_biUnion (fun _ hi _ hj hij => hs.disjoint _ (hM hi) _ (hM hj) hij),
      Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t h
    rw [hs.card_image (hM h) Subset.rfl]
    exact hs.large t (hM h) (hne t h)
  have hp : (0:ℝ) < M.card * (ε*A.card/(32*T.card)) := by positivity
  have hlog := log_le_log hp hY
  have hmark := log_le_log (prod_pos fun i _ => hμ i) hcnt
  rw [log_prod (fun i _ => (hμ i).ne'),log_mul hmp.ne' (by positivity)] at hmark
  rw [log_mul hmp.ne' (by positivity),log_div (by positivity) (by positivity),
    log_mul hε.ne' hA.ne',log_mul (by norm_num) ht.ne'] at hlog
  rw [log_div (by norm_num) hε.ne']
  exact ⟨card_pos.mp (by exact_mod_cast hp.trans_le hY),by unfold Y at hlog; linarith only [hmark,hlog]⟩

end Bukh.Rank.Moving
