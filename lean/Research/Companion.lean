import Research.FromWindows
import Research.Inner

/-!
Specialization of the proper convex cover at p = u. The checked
source is Bukh.starting_cover in the pinned dilates-convex-covers
package. Research.Starting converts its parameters to this interface.
-/
noncomputable section
namespace Bukh.Rank
open Finset Real
open scoped Pointwise Classical

variable {G : Type} [AddCommGroup G] {A : Finset G} {C D K ε : ℝ}

def CompanionCover (A : Finset G) (K D : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Inner.Body (Grid r) (Fin r → ℝ)) (φ : Grid r →+ G)
    (H : AddSubgroup G) (hf : H.carrier.Finite) (T : Finset G),
    (∀ z i, B.u z i = (z i : ℝ)) ∧
    (∀ x ∈ A, ∃ t ∈ T, ∃ y ∈ H, ∃ z ∈ B.points, x = t + (y + φ z)) ∧
    (∀ y ∈ H, ∀ y' ∈ H, ∀ z ∈ B.points, ∀ z' ∈ B.points,
      y + φ z = y' + φ z' → y = y' ∧ z = z') ∧
    (r:ℝ) ≤ D * kappa K ∧ log T.card ≤ D * scaleR K 1 ∧
    log (hf.toFinset.card * (B.points.card:ℝ)) - log A.card ≤ D * scaleR K 1

private lemma scale_comparison (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1) :
    kappa K * (1/2) ≤ scaleR K 1 ∧ scaleR K 1 ≤ scaleR K ε := by
  have h := kappa_one hk
  have h0 : 0 < kappa K := by linarith
  have ht : 1/2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by positivity)
    rw [log_inv] at hh
    linarith
  unfold scaleR
  rw [div_one]
  exact ⟨mul_le_mul_of_nonneg_left (ht.trans (log_le_log (by norm_num) (by linarith))) h0.le,
    mul_le_mul_of_nonneg_left (log_le_log (by linarith)
      (le_div_iff₀ hε |>.mpr (mul_le_of_le_one_right (by linarith) hε'))) h0.le⟩

private lemma inner_loss (hk : 2 ≤ K) (hd : 2 ≤ D) {r : ℕ}
    (hr : (r:ℝ) ≤ D*kappa K) :
    log ((24*((r:ℝ)+1))^r) ≤ 49*D^2 * scaleR K 1 := by
  have hx := kappa_one hk
  have hD : 0 < D := by linarith
  have hx' : 0 < kappa K := by linarith
  have hm := log_le_log (show 0 < 24*((r:ℝ)+1) by positivity)
    (show 24*((r:ℝ)+1) ≤ 24*D*(2+kappa K) by nlinarith)
  rw [log_mul (x:=24*D) (by positivity) (by positivity)] at hm
  have hl : 1/2 ≤ log (2 + kappa K) := by
    have := (scale_comparison hk zero_lt_one le_rfl).1
    rw [scaleR, div_one] at this
    exact le_of_mul_le_mul_left this hx'
  have hu : log (24*((r:ℝ)+1)) ≤ 49 * D * log (2+kappa K) := by
    have h₁ := mul_le_mul_of_nonneg_left hl hD.le
    have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ log (2+kappa K) by linarith)
    linarith [log_le_sub_one_of_pos (show 0 < 24*D by positivity)]
  rw [log_pow, scaleR, div_one]
  exact (mul_le_mul hr hu (log_nonneg (by linarith)) (by positivity)).trans_eq (by ring)

/-- The finite image of all pairs with a subgroup entry. -/
def progression {d : ℕ} {H : AddSubgroup G} (hf : H.carrier.Finite)
    (φ : Grid d →+ G) (B : Finset (Grid d)) : Finset G :=
  hf.toFinset + B.image φ

lemma progression_mem {d : ℕ} {H : AddSubgroup G} (hf : H.carrier.Finite)
    (φ : Grid d →+ G) (B : Finset (Grid d)) (x : G) :
    x ∈ progression hf φ B ↔ ∃ y ∈ H, ∃ z ∈ B, x = y + φ z := by
  simp [progression, mem_add, mem_image,eq_comm]

lemma progression_card {d : ℕ} {H : AddSubgroup G} (hf : H.carrier.Finite)
    (φ : Grid d →+ G) (B : Finset (Grid d)) :
    (progression hf φ B).card ≤ hf.toFinset.card * B.card :=
  card_add_le.trans (Nat.mul_le_mul_left _ card_image_le)

lemma covers_trans {B S T P : Finset G} (hc : Covers A T B) (hs : Covers B S P) :
    Covers A (T+S) P := by
  intro x hx
  obtain ⟨t,ht,y,hy,rfl⟩ := hc x hx
  obtain ⟨s,hs',p,hp,rfl⟩ := hs y hy
  exact ⟨t+s,add_mem_add ht hs',p,hp,(add_assoc _ _ _).symm⟩

theorem start_of_companion (ha : A.Nonempty) (hk : 2 ≤ K) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hd : 2 ≤ D) (hC : 100*D^2 ≤ C) (h : CompanionCover A K D) :
    Start A K ε C D := by
  obtain ⟨r,B,φ,H,hf,T,_,hc,hi,hr,hT,hP⟩ := h
  let P := progression hf φ B.points
  have hcov : Covers A T P := by
    intro x hx
    obtain ⟨t,ht,y,hy,z,hz,rfl⟩ := hc x hx
    exact ⟨t,ht,_,(progression_mem hf φ B.points _).mpr ⟨y,hy,z,hz,rfl⟩,rfl⟩
  obtain ⟨S,d,F,_,hsub,hp,hs,hd',ht⟩ :=
    inner_box B φ H hf P (progression_mem hf φ B.points) hi
  simp only [Grid,Module.finrank_pi,Fintype.card_fin] at hd' ht
  have hc' := covers_trans hcov hs
  refine ⟨_,_,d,hc',hp,(Nat.cast_le.mpr hd').trans hr,?_⟩
  obtain ⟨hts,hq⟩ := card_pos_of_cover ha hc'
  have htp := (card_pos_of_cover ha hcov).1
  have hT' : log (T+S).card ≤ log T.card + 49 * D^2 * scaleR K 1 := by
    have hm : ((T+S).card:ℝ) ≤ T.card * ((24*((r:ℝ)+1))^r) := by
      exact_mod_cast card_add_le.trans (Nat.mul_le_mul_left T.card ht)
    apply (log_le_log hts hm).trans
    rw [log_mul htp.ne' (by positivity)]
    gcongr
    exact inner_loss hk hd hr
  have hP' : log (F.box F.l).card ≤ log (hf.toFinset.card * (B.points.card:ℝ)) :=
    log_le_log hq (by exact_mod_cast (card_le_card hsub).trans (progression_card hf φ B.points))
  obtain ⟨hx,hy⟩ := scale_comparison hk hε hε'
  have h₁ := kappa_one hk
  have h₂ := mul_le_mul (show 3*D + 98*D^2 ≤ C by nlinarith) hy
    (by linarith : 0 ≤ scaleR K 1) (by nlinarith)
  rw [(cost_split ha hc').1,densityCost]
  linarith only [h₂,hT,hP,hT',hP']

end Bukh.Rank
