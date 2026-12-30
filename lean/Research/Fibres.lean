import Research.Normalize

/-! Removing a prescribed set of axes. A different fixed parameter tuple
is allowed in each old translate. -/
noncomputable section
namespace Bukh.Rank.Frame
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] {r : ℕ} (F : Frame G r) (I : Finset (Fin r))

def cut : Fin r → ℕ := fun i => if i ∈ I then 0 else F.l i

lemma cut_le : F.cut I ≤ F.l := by
  intro i
  simp only [cut]
  split <;> simp

theorem cut_proper : ProperBox (F.box (F.cut I)) (r-I.card) 1 := by
  have h := F.trimmed (u:=F.cut I) (m:=1) (fun i => by simpa using F.cut_le I i)
  have hd : Fintype.card {i // 0 < F.cut I i} = r - I.card := by
    have he : (fun i => 0 < F.cut I i) = (fun i => i ∉ I) := by
      funext i
      by_cases hi : i ∈ I <;> simp [cut,hi,F.pos]
    change Fintype.card (Subtype (fun i => 0 < F.cut I i)) = _
    simp only [Fintype.card_subtype]
    have he' : (univ.filter (fun i => 0 < F.cut I i)) = univ.filter (fun i => i ∉ I) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact iff_of_eq (congrFun he i)
    rw [he', ← Fintype.card_subtype, Fintype.card_subtype_compl (fun i => i ∈ I)]
    simp
  rw [hd] at h
  exact h

theorem cut_card :
    (F.box (F.cut I)).card * (∏ i ∈ I, (2*F.l i+1)) = (F.box F.l).card := by
  rw [F.card_box (F.cut_le I), F.card_box le_rfl, mul_assoc]
  congr 1
  have eq : (∏ i, (2*F.cut I i+1)) = ∏ i ∈ univ with i ∉ I, (2*F.l i+1) := by
    have h : (fun i => 2*F.cut I i+1) =
        (fun i => if i ∈ I then 1 else 2*F.l i+1) := by
      funext i
      by_cases hi : i ∈ I <;> simp [cut,hi]
    rw [h,prod_ite]
    simp
  rw [eq,mul_comm]
  simpa using prod_filter_mul_prod_filter_not univ (fun i => i ∈ I) (fun i => 2*F.l i+1)

/-- Points come from one fibre over the deleted coordinates in each
translate. This hypothesis is expressed entirely in the original parameters. -/
def Fibres (B T : Finset G) : Prop :=
  ∃ w : G → Grid r, ∀ x ∈ B, ∃ t ∈ T, ∃ y ∈ F.H, ∃ z : Grid r,
    (∀ i, (z i).natAbs ≤ F.l i) ∧ (∀ i ∈ I, z i = w t i) ∧ x = t + (y + F.φ z)

theorem fibre_cover {B T : Finset G} (h : F.Fibres I B T) :
    ∃ S : Finset G, Covers B S (F.box (F.cut I)) ∧ S.card ≤ T.card := by
  obtain ⟨w,hw⟩ := h
  let v : G → Grid r := fun t i => if i ∈ I then w t i else 0
  refine ⟨T.image (fun t => t + F.φ (v t)),?_,card_image_le⟩
  intro x hx
  obtain ⟨t,ht,y,hy,z,hz,he,rfl⟩ := hw _ hx
  refine ⟨_,mem_image.mpr ⟨t,ht,rfl⟩,_,F.mem_box.mpr ⟨y,hy,z-v t,?_,rfl⟩,?_⟩
  · intro i
    by_cases hi : i ∈ I
    · simp [v,cut,hi,he i hi]
    · simpa [v,cut,hi] using hz i
  · rw [map_sub,add_assoc,add_left_comm (F.φ (v t)), add_sub_cancel]

end Bukh.Rank.Frame
