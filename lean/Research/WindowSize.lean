import Research.MeshCoordinates
import Research.Pieces

/-! Side lengths before conversion to mesh units. A slot is one window.
Its span also includes the range of the original box, in order to count
all positions that can meet a whole translate. -/
noncomputable section
namespace Bukh.Rank.Moving

open Finset Module InnerProductSpace Real
open scoped Classical InnerProductSpace

variable {G : Type} [AddCommGroup G] {r s d m : ℕ}
    (F : Frame G r) (β : Basis (Fin s) ℝ (Dual.relSpace F))
    (ι : Fin s ⊕ Fin d ≃ Fin r)

def spanSize (i : Fin r) :=
  Sum.elim (fun j => Dual.window r (β j)) (fun _ => 4*√r) (ι.symm i)

def slotSize (i : Fin r) :=
  Sum.elim (fun j => Dual.delta r (β j)) (fun _ => 2*√r) (ι.symm i)

@[simp] lemma spanSize_left (i : Fin s) :
    spanSize F β ι (ι (.inl i)) = Dual.window r (β i) := by simp [spanSize]

@[simp] lemma spanSize_right (i : Fin d) :
    spanSize F β ι (ι (.inr i)) = 4*√r := by simp [spanSize]

@[simp] lemma slotSize_left (i : Fin s) :
    slotSize F β ι (ι (.inl i)) = Dual.delta r (β i) := by simp [slotSize]

@[simp] lemma slotSize_right (i : Fin d) :
    slotSize F β ι (ι (.inr i)) = 2*√r := by simp [slotSize]

lemma spanSize_bound (i : Fin s) :
    spanSize F β ι (ι (.inl i)) ≤ 4*√r*‖β i‖ := by
  rw [spanSize_left]
  exact Dual.window_bound _ _

lemma slotSize_pos (hr : 1 ≤ r) (i : Fin r) : 0 < slotSize F β ι i := by
  obtain ⟨j,rfl⟩ := ι.surjective i
  cases j with
  | inl j =>
    rw [slotSize_left,Dual.delta,Dual.width]
    have h := norm_pos_iff.mpr (β.ne_zero j)
    positivity
  | inr j => rw [slotSize_right]; positivity

lemma spanSize_nonneg (i : Fin r) : 0 ≤ spanSize F β ι i := by
  obtain ⟨j,rfl⟩ := ι.surjective i
  cases j with
  | inl j => rw [spanSize_left]; exact Dual.window_nonneg _ _
  | inr j => rw [spanSize_right]; positivity

lemma slotSize_le (i : Fin r) : slotSize F β ι i ≤ spanSize F β ι i := by
  obtain ⟨j,rfl⟩ := ι.surjective i
  cases j with
  | inl j =>
    rw [slotSize_left,spanSize_left,Dual.window]
    exact le_add_of_nonneg_left (by unfold Dual.width; positivity)
  | inr j =>
    rw [slotSize_right,spanSize_right]
    gcongr
    norm_num

lemma spanSize_prod
    (hw : (∏ i, Dual.window r (β i)) ≤ (16 * √r * (s + 1)) ^ s *
      ((s : ℝ) + 1)^(2*s) * ∏ i, Dual.delta r (β i)) :
    (∏ i, spanSize F β ι i) ≤ (16 * √r * (s + 1)) ^ s * ((s : ℝ) + 1)^(2*s) *
      2^d * ∏ i, slotSize F β ι i := by
  rw [← Equiv.prod_comp ι (spanSize F β ι),← Equiv.prod_comp ι (slotSize F β ι),
    Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [spanSize_left,spanSize_right,slotSize_left,slotSize_right,prod_const,
    card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (4*√r)^d)).trans_eq ?_
  rw [show 4*√r = 2*(2*√r) by ring, mul_pow (2:ℝ) (2*√r) d]
  exact mul_mul_mul_comm _ _ _ _

variable {L : Fin r → ℕ}

lemma slot_period (hL : ∀ i, (L i:ℝ) ≤ 2*m*slotSize F β ι i) :
    ∀ i ∈ circles ι, L i ≤ 2*m := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have h := hL (ι (.inl j))
  rw [slotSize_left] at h
  have h1 : Dual.delta r (β j) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  exact_mod_cast h.trans (mul_le_of_le_one_right (by positivity) h1)

lemma slot_width (e : OrthonormalBasis (Fin d) ℝ (Dual.relSpace F)ᗮ)
    (hm : 0 < m) (hL : ∀ i, (L i:ℝ) ≤ 2*m*slotSize F β ι i)
    (p q : Grid r × F.H)
    (hp : ∀ i, |meshCoord F β e ι m p i - meshCoord F β e ι m q i| ≤ (L i:ℝ))
    (a : Fin s) : |Dual.angle F β p a - Dual.angle F β q a| ≤ 1/8 := by
  have h := (hp (ι (.inl a))).trans (hL _)
  have hm' : 0 < 2*(m:ℝ) := by positivity
  rw [meshCoord_left, meshCoord_left, ← mul_sub, abs_mul, abs_of_pos hm', slotSize_left] at h
  exact (le_of_mul_le_mul_left h hm').trans (min_le_right _ _)

lemma slot_diam (e : OrthonormalBasis (Fin d) ℝ (Dual.relSpace F)ᗮ)
    (hL : ∀ i, (L i:ℝ) ≤ 2*m*slotSize F β ι i)
    {A T : Finset G} {ε : ℝ} {S : G → Finset (Grid r × F.H)}
    (hs : Pieces A T F ε S) :
    ∀ t ∈ T, ∀ a ∈ S t, ∀ b ∈ S t, ∀ i,
      meshCoord F β e ι m a i - meshCoord F β e ι m b i + L i ≤ 2*m*spanSize F β ι i := by
  intro t ht a ha b hb i
  have ha' := hs.bound t ht a ha
  have hb' := hs.bound t ht b hb
  have hm : 0 ≤ 2*(m:ℝ) := by positivity
  refine (add_le_add le_rfl (hL i)).trans ?_
  obtain ⟨j,rfl⟩ := ι.surjective i
  cases j with
  | inl j =>
    rw [meshCoord_left,meshCoord_left,← mul_sub,slotSize_left,spanSize_left,
      Dual.window,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Dual.angle_width F β ha' hb' j)) hm) le_rfl
  | inr j =>
    have h := Dual.range_width (e j).val (Projection.coords_le F ha') (Projection.coords_le F hb')
    rw [Dual.width, show ‖(e j).val‖ = 1 from e.norm_eq_one j,mul_one,
      real_inner_comm (e j).val (Projection.coords F a.1),
      real_inner_comm (e j).val (Projection.coords F b.1)] at h
    rw [meshCoord_right,meshCoord_right,← mul_sub,slotSize_right,spanSize_right,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [(le_abs_self _).trans h]) hm

end Bukh.Rank.Moving
