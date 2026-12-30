import Research.Dual
import Research.Layers
import Research.Small

/-!
The finite position-cell calculation. Cell weights are measured in units
of the volume of one original window. Each retained element must occur
with total weight one, each sum with weight at most 2^r.
-/

noncomputable section
namespace Bukh.Rank
open Finset Module Real Layers
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] {A : Finset G} {r s t : ℕ}
  {ι κ : Type} {U : Finset ι} {V : Finset κ} {μ : ι → ℝ}
  {ν : κ → ℝ} {ε K : ℝ}

/-- Count incidences using the given weights on cells. -/
lemma incidence {α : Type} (X : Finset α) (Y : ι → Finset α) (U : Finset ι)
    (μ : ι → ℝ) (hs : ∀ i ∈ U, Y i ⊆ X) :
    ∑ i ∈ U, μ i * (Y i).card = ∑ x ∈ X, ∑ i ∈ U, if x ∈ Y i then μ i else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : (X.filter fun x => x ∈ Y i) = Y i := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hs i hi h,h⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

variable {F : Frame G r} {B : ι → Finset (Grid r × F.H)}

/-- A cell of input positions contains the indicated lifts, relative to
one representative per coset. -/
def points (F : Frame G r) (g : ι → G) (B : ι → Finset (Grid r × F.H)) (i : ι) :=
  (B i).image fun p => g i + Dual.psi F p

def InputMass (A : Finset G) (F : Frame G r) (U : Finset ι) (μ : ι → ℝ)
    (g : ι → G) (B : ι → Finset (Grid r × F.H)) (ε : ℝ) : Prop :=
  ∃ S : Finset G, S ⊆ A ∧ (1-ε/32)*A.card ≤ (S.card:ℝ) ∧
    (∀ i ∈ U, points F g B i ⊆ S) ∧
    ∀ x ∈ S, (∑ i ∈ U, if x ∈ points F g B i then μ i else 0) = 1

lemma input_mass {g : ι → G} (hμ : ∀ i ∈ U, 0 ≤ μ i) (h : InputMass A F U μ g B ε) :
    (1-ε/32)*A.card ≤ ∑ i ∈ U, μ i * (B i).card := by
  obtain ⟨S,_,hs,hi,hx⟩ := h
  apply hs.trans
  have he := incidence S (points F g B) U μ hi
  rw [sum_congr (s₂:=S) rfl hx,sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hμ i h)

/-- The angular expansion remains local to pairs of layers. The other
conditions say exactly which cells meet after adding positions, and
bound the total weight in which each element of A+A occurs. -/
def OutputMass (A : Finset G) (F : Frame G r) [Fintype F.H] (U : Finset ι)
    (μ : ι → ℝ) (g : ι → G) (B : ι → Finset (Grid r × F.H))
    (axes : List (Fin r)) (t : ℕ) (ε : ℝ) : Prop :=
  ∃ (s : ℕ) (β : Basis (Fin s) ℝ (Dual.relSpace F)) (κ C : Type) (_ : AddCommGroup C)
    (V : Finset κ) (ν : κ → ℝ) (Y : κ → Finset G) (I J : Finset C)
    (c : ι → C) (d : κ → C) (hit : ι → ι → κ → Prop) (θ : ℝ),
    Submodule.span ℤ (Set.range β) = Dual.dual (Dual.relLattice F) ∧
    Set.BijOn (Dual.coords β) (Dual.relLattice F : Set _) Set.univ ∧
    (∀ i ∈ U, ∀ p ∈ B i, ∀ q ∈ B i, ∀ a,
      |Dual.angle F β p a - Dual.angle F β q a| ≤ 1/8) ∧
    t ≤ r ∧ θ ≤ ε/32 ∧ (∀ i ∈ U, c i ∈ I) ∧ (∀ y ∈ V, d y ∈ J) ∧
    (∀ y ∈ V, 0 ≤ ν y) ∧ (∀ a ∈ I, ∀ b ∈ I, a+b ∈ J) ∧
    (∀ i ∈ U, ∀ j ∈ U, ∀ y ∈ V, hit i j y →
      d y = c i + c j ∧ points F g B i + points F g B j ⊆ Y y) ∧
    PairExpansion I U V μ ν c hit (fun i => expansionWeight axes (B i))
      (2^(r-t) * exp (-θ)) ∧
    (∀ y ∈ V, Y y ⊆ A + A) ∧
    ∀ x ∈ A + A, (∑ y ∈ V, if x ∈ Y y then ν y else 0) ≤ 2^r

lemma output_mass [Fintype F.H] {g : ι → G} {axes : List (Fin r)}
    (ha : A.Nonempty) (hK : doubling A ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (haxes : ∀ i, i ∈ axes) (hμ : ∀ i ∈ U, 0 ≤ μ i)
    (h : OutputMass A F U μ g B axes t ε) :
    (∑ i ∈ U, μ i * expansionWeight axes (B i)) ≤ 2^t * ((1+ε/16) * K * A.card) := by
  obtain ⟨s,β,κ,C,inst,V,ν,Y,I,J,c,d,hit,θ,hβ,hb,hwidth,ht,hθ,hc,hd,hν,hij,hh,hp,hy,hcount⟩ := h
  let : DecidableEq F.H := fun p q => Classical.propDecidable (p = q)
  apply expansion_bound (M:=fun y => (Y y).card) haxes ht hε.le hε' hθ hc hd hμ hν hij _ hp
  · rw [incidence (A+A) Y V ν hy]
    have hcnt := sum_le_sum hcount
    rw [sum_const,nsmul_eq_mul,mul_comm] at hcnt
    rw [doubling_eq,div_le_iff₀ (by exact_mod_cast card_pos.mpr ha : 0 < (A.card:ℝ))] at hK
    exact hcnt.trans (mul_le_mul_of_nonneg_left hK (by positivity))
  intro i hi j hj y hy' hhit
  obtain ⟨he,hs⟩ := hh i hi j hj y hy' hhit
  refine ⟨he,card_le_card_of_injOn (fun p => g i + g j + Dual.psi F p) ?_ ?_⟩
  · intro z hz
    obtain ⟨p,hp',q,hq,rfl⟩ := mem_add.mp hz
    change g i + g j + Dual.psi F (p+q) ∈ Y y
    rw [map_add, add_add_add_comm]
    exact hs (add_mem_add (mem_image_of_mem _ hp') (mem_image_of_mem _ hq))
  intro z hz w hw e
  obtain ⟨p,hp',q,hq,rfl⟩ := mem_add.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hw
  exact Dual.window_injective F β hβ hb (hwidth i hi) (hwidth j hj)
    p hp' q hq u hu v hv (add_left_cancel e)

end Bukh.Rank
