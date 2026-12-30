import Research.Strip
import Research.MeshBounds
import Research.Compression
import Research.Flags

/-! Recover the cost of the marked relations from one position fibre.
All coordinates in this argument are indexed from zero. -/
noncomputable section
namespace Bukh.Rank.Moving
open Finset Real Bukh.Rank.Dual
open scoped Classical

variable {G P C : Type} [AddCommGroup G] [AddCommGroup P] {r s d m e q : ℕ} {ε : ℝ}

def arc (ι : Fin s ⊕ Fin d ≃ Fin r) (i : Fin s) := ι (.inl i)

lemma arc_injective (ι : Fin s ⊕ Fin d ≃ Fin r) : Function.Injective (arc ι) :=
  ι.injective.comp Sum.inl_injective

lemma arc_take (ι : Fin s ⊕ Fin d ≃ Fin r) (q : ℕ) :
    ((List.ofFn (arc ι)).take q).toFinset = (initial s q).image (arc ι) := by
  ext i
  rw [List.mem_toFinset,List.mem_take_iff_getElem,mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' := lt_min_iff.mp hj
    refine ⟨⟨j,by simpa using hj'.2⟩,mem_initial.mpr hj'.1,?_⟩
    simpa only [List.getElem_ofFn] using he
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.val,lt_min (mem_initial.mp hj) (by simp),by simp⟩

lemma pull_marks {ι : Fin s ⊕ Fin d ≃ Fin r} {J : Finset (Fin r)}
    (h : J ⊆ univ.image (arc ι)) :
    ∃ I : Finset (Fin s), I.image (arc ι) = J := by
  refine ⟨univ.filter fun i => arc ι i ∈ J,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (h hi)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hi⟩,rfl⟩

variable {ψ : P →+ G} {f : P →+ (Fin r → ℝ)} {g : C → G} {I : Finset (Fin r)}
    {L : Fin r → ℕ} {W : Fin r → ℝ} {U : Finset (C × Grid r)} {S : G → Finset P}
    {T : Finset G} {B : C × Grid r → Finset P}

/-- The weight recovered from this fibre pays for the marked minima.
The same set M admits simultaneous lifts in all remaining coordinates. -/
theorem strip_count (H : Layout ψ f g I m L W U S T B)
    (ι : Fin s ⊕ Fin d ≃ Fin r) (J : Finset (Fin s))
    (μ w : Fin s → ℝ) (hμ : ∀ i, 0 < μ i)
    (hw : ∀ K : Finset (Fin s), (∏ i ∈ K, w i * μ i) ≤
      (4 * √r * s) ^ K.card * ((s:ℝ)+1)^(2*s))
    (hW : ∀ i, W (arc ι i) = 2*(m:ℝ)*w i)
    (he : 0 < e) (hε : 0 < ε) (hε' : ε ≤ 1) (hgrid : (m:ℝ)*(ε/(256*r)) ≤ e)
    (hr : 1 ≤ r) (hs : s ≤ r)
    (hf : ∀ first last : List (Fin r), first ++ last = List.ofFn (arc ι) →
      ∃ (c : C) (z : Grid r) (E : Finset (Grid r)), E.Nonempty ∧
        (∀ x ∈ E, (c,x) ∈ U ∧ ∀ i ∉ first, x i = z i) ∧
        e ^ (J.image (arc ι) ∩ first.toFinset).card ≤
          (E.image (Compression.project (J.image (arc ι) ∩ first.toFinset))).card)
    (q : ℕ) :
    ∃ (M : Finset G) (c : C) (p₀ : P), M.Nonempty ∧ M ⊆ T ∧
      (∏ i ∈ J ∩ initial s q, μ i) ≤ M.card * (4096*((r:ℝ)+1)^5/ε)^r ∧
      ∀ t ∈ M, (S t).Nonempty ∧ ∀ a ∈ S t, ∃ p : P, t + ψ a = g c + ψ p ∧
        (∀ i : Fin s, q ≤ i.val → |f p (arc ι i) - f p₀ (arc ι i)| ≤ W (arc ι i)) ∧
        (∀ i : Fin d, |f p (ι (.inr i)) - f p₀ (ι (.inr i))| ≤ W (ι (.inr i))) := by
  obtain ⟨c,z,E,hE,hU,hbig⟩ := hf _ _ (List.take_append_drop q _)
  rw [arc_take,← image_inter _ _ (arc_injective ι),card_image_of_injective _ (arc_injective ι)] at hbig
  let D := (initial s q).image (arc ι)
  let K := J ∩ initial s q
  let N := K.image (arc ι)
  have htail (x) (hx : x ∈ E) (y) (hy : y ∈ E) (i) (hi : i ∉ D) : x i = y i := by
    have hi' : i ∉ (List.ofFn (arc ι)).take q := by
      rw [← List.mem_toFinset,arc_take]; exact hi
    exact ((hU _ hx).2 i hi').trans ((hU _ hy).2 i hi').symm
  have hpr (x y : Grid r) (h : ∀ i ∈ N, x i = y i) :
      Compression.project N x = Compression.project N y := by
    ext i
    by_cases hi : i ∈ N
    · simp [Compression.project,hi,h _ hi]
    · simp [Compression.project,hi]
  obtain ⟨M,p₀,hm,hsub,hcnt,hl⟩ := H.strip hE (fun _ hx => (hU _ hx).1) D N htail _ hpr
  refine ⟨M,c,p₀,hm,hsub,?_,?_⟩
  · have hpow : (∏ i ∈ N, 2 * W i) = (4*(m:ℝ))^K.card * ∏ i ∈ K, w i := by
      unfold N
      rw [prod_image (arc_injective ι).injOn]
      calc
        _ = ∏ i ∈ K, 4*(m:ℝ) * w i := prod_congr rfl fun i _ => by rw [hW]; ring
        _ = _ := by rw [prod_mul_distrib,prod_const]
    rw [hpow] at hcnt
    have hp := (Nat.cast_le (α:=ℝ) |>.mpr hbig).trans hcnt
    rw [Nat.cast_pow] at hp
    exact marked_bound he hε hε' hgrid hr hs
      ((card_le_univ K).trans_eq (Fintype.card_fin _)) (by positivity)
      (prod_nonneg fun i _ => (hμ i).le) hp (by rw [← prod_mul_distrib]; exact hw K)
  intro t ht
  refine ⟨(hl _ ht).1,fun a ha => ?_⟩
  obtain ⟨p,heq,h⟩ := (hl t ht).2 a ha
  refine ⟨p,heq,fun i hi => h _ ?_,fun i => h _ ?_⟩
  · intro hi'
    obtain ⟨j,hj,hji⟩ := mem_image.mp hi'
    exact (not_lt.mpr hi) (arc_injective ι hji ▸ mem_initial.mp hj)
  · simp [D,arc]

end Bukh.Rank.Moving
