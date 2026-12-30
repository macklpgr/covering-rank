import Research.MeshMass
import Research.MeshExpansion

/-!
Normalize the counts on one fine mesh. Decreasing the common output mass
absorbs the rounding error in the incidence bound. The same factor enters
the exponent in the expansion estimate. The order of the parameter
compressions can be chosen after constructing the family of lifts.
-/

noncomputable section
namespace Bukh.Rank.Mesh
open Finset Module Angular Real
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] {r s m e : ℕ} {S A : Finset G} {ε : ℝ}

/-- The cost of the angular cut and the incidence correction together. -/
private lemma losses (I : Finset (Fin r)) (hr : 1 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ε / (256*r) ≤ 1/4 ∧ 4 * I.card * (ε / (256*r)) + ε/64 ≤ ε/32 := by
  have hi : (I.card:ℝ) ≤ r := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r:ℝ) := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · refine (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ ε/(256*r)))
      (ε/64)).trans ?_
    field_simp
    norm_num

/-- The lift incidence conditions, the two mass estimates, and a common
set of marked coordinates with a large projected fibre for every prefix. -/
theorem cell_masses (F : Frame G r) [Fintype F.H] (β : Basis (Fin s) ℝ (Dual.relSpace F))
    (I : Finset (Fin r)) (circles : List (Fin r)) (L : Fin r → ℕ)
    (f : Grid r × F.H →+ (Fin r → ℝ))
    (ha : A.Nonempty) (hr : 1 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : Submodule.span ℤ (Set.range β) = Dual.dual (Dual.relLattice F))
    (hb : Set.BijOn (Dual.coords β) (Dual.relLattice F : Set _) Set.univ)
    (hc : ∀ i, i ∈ circles ↔ i ∈ I) (hn : circles.Nodup)
    (hm : 0 < m) (he : (e:ℝ) ≤ 2*m*(ε/(256*r)))
    (hL : ∀ i, 0 < L i) (hper : ∀ i ∈ I, L i ≤ 2*m)
    (hscale : (↑(∏ i, (2*L i+2)):ℝ) * ((∏ i, (L i:ℝ))⁻¹ * exp (-(ε/64))) ≤ 2^r)
    (hsur : ∀ k : Grid r, ∃ p ∈ (Dual.psi F).ker, ∀ i, f p i =
      if i ∈ I then 2*(m:ℝ)*(k i:ℝ) else 0)
    (hint : ∀ p ∈ (Dual.psi F).ker, ∀ i, ∃ a : ℤ, f p i =
      if i ∈ I then 2*(m:ℝ)*(a:ℝ) else 0)
    (hw : ∀ p q : Grid r × F.H, (∀ i, |f p i - f q i| ≤ (L i:ℝ)) →
      ∀ a, |Dual.angle F β p a - Dual.angle F β q a| ≤ 1/8)
    (hS : S ⊆ A) (hsize : (1-ε/32)*A.card ≤ (S.card:ℝ)) :
    ∃ (U : Finset (Coset F × Grid r)) (g : Coset F → G)
      (B : Coset F × Grid r → Finset (Grid r × F.H)),
      U.Nonempty ∧ (∀ c, QuotientAddGroup.mk (g c) = c) ∧
      (∀ u ∈ U, ∀ i ∈ I, 0 ≤ u.2 i ∧ u.2 i < (↑(2*m : ℕ):ℤ)) ∧
      (∀ u ∈ U, (B u).Nonempty) ∧
      (∀ u ∈ U, ∀ p ∈ B u, g u.1 + Dual.psi F p ∈ S ∧
        ∀ i, (u.2 i:ℝ) ≤ f p i ∧ f p i < u.2 i + (L i:ℝ)) ∧
      InputMass A F U (fun _ => (∏ i, (L i:ℝ))⁻¹) (fun u => g u.1) B ε ∧
      ∀ axes : List (Fin r), ∃ J ⊆ I,
        OutputMass A F U (fun _ => (∏ i, (L i:ℝ))⁻¹) (fun u => g u.1) B axes J.card ε ∧
        ∀ first last : List (Fin r), first ++ last = circles →
          ∃ (c : Coset F) (z : Grid r) (E : Finset (Grid r)), E.Nonempty ∧
            (∀ x ∈ E, (c,x) ∈ U ∧ ∀ i ∉ first, x i = z i) ∧
            e ^ (J ∩ first.toFinset).card ≤
              (E.image (Compression.project (J ∩ first.toFinset))).card := by
  obtain ⟨U,V,g,B,Y,shift,hg,hp,hne,hB,hin,hh,hy,hcnt⟩ :=
    cells F I m L f hm hL hper hsur hint hS hsize
  let w := (∏ i, (L i:ℝ))⁻¹
  have hwp : 0 ≤ w := by unfold w; positivity
  have hu : U.Nonempty := by
    have hpos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
    have h := input_mass (fun _ _ => hwp) hin
    by_contra hnu
    rw [not_nonempty_iff_eq_empty.mp hnu, sum_empty] at h
    exact (mul_pos (by linarith : 0 < 1-ε/32) hpos).not_ge h
  refine ⟨U,g,B,hu,hg,hp,hne,hB,hin,?_⟩
  intro axes
  let D := U.image Prod.fst
  let D' := D + D ∪ V.image Prod.fst
  obtain ⟨hη,hθ⟩ := losses I hr hε hε'
  have hperiod : InPeriod I m (U.image Prod.snd) := by
    intro z hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    exact hp u hu'
  obtain ⟨J,hJ,hpair,hpref⟩ :=
    mesh_expansion U V D (fun u => expansionWeight axes (B u)) shift
      (τ := ε/64) hu hc hn hm he hη hwp hperiod
      (fun a ha' b hb' y h => (hh a ha' b hb' y h).1)
  refine ⟨J,hJ,?_,hpref⟩
  have hv : 0 ≤ w * exp (-(ε/64)) := mul_nonneg hwp (exp_pos _).le
  refine ⟨s,β,Coset F × Grid r,Coset F,inferInstance,V,fun _ => w * exp (-(ε/64)),
    Y,D,D',Prod.fst,Prod.fst,meshHit I m shift,4 * I.card * (ε/(256*r)) + ε/64,
    hβ,hb,?_,(card_le_univ J).trans_eq (Fintype.card_fin _),hθ,fun u h => mem_image_of_mem _ h,
    fun u h => mem_union_right _ (mem_image_of_mem _ h),fun _ _ => hv,
    fun _ ha' _ hb' => mem_union_left _ (add_mem_add ha' hb'),?_,hpair,hy,?_⟩
  · intro u hu' p hp' q hq
    apply hw
    intro i
    have h₁ := (hB u hu' p hp').2 i
    have h₂ := (hB u hu' q hq).2 i
    exact abs_le.mpr ⟨by linarith only [h₁,h₂], by linarith only [h₁,h₂]⟩
  · intro a ha' b hb' y _ hit
    exact ⟨hit.1,(hh a ha' b hb' y hit).2⟩
  · intro x hx
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcnt x hx)) hv).trans hscale

end Bukh.Rank.Mesh
