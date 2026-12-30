import Research.InnerAxes
import Research.Shrink
import Research.Ruzsa
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Passing from a proper convex coset progression to an inner proper
coset box. The subgroup is unchanged and the translate count is explicit. -/

noncomputable section
namespace Bukh.Rank
open Finset
open scoped Pointwise Classical

variable {d : ℕ} {L E G : Type} [AddCommGroup L] [AddCommGroup E]
  [Module ℝ E] [AddCommGroup G]

namespace Inner

private theorem grid_cover (B : Body (Grid d) E) (φ : Grid d →+ G)
    (H : AddSubgroup G) (hf : H.carrier.Finite) (A : Finset G)
    (hA : ∀ x, x ∈ A ↔ ∃ y ∈ H, ∃ z ∈ B.points, x = y + φ z)
    (hi : ∀ y ∈ H, ∀ y' ∈ H, ∀ z ∈ B.points, ∀ z' ∈ B.points,
      y + φ z = y' + φ z' → y = y' ∧ z = z') :
    ∃ (T : Finset G) (r : ℕ) (F : Frame G r), F.H = H ∧ F.box F.l ⊆ A ∧
      ProperBox (F.box F.l) r 1 ∧ Covers A T (F.box F.l) ∧ r ≤ d ∧
      T.card ≤ (24 * (d+1))^d := by
  obtain ⟨r,l,ψ,hr,hl,hψ,hb,hc⟩ := inner_axes B
  let F : Frame G r := ⟨H, hf, φ.comp ψ, l, hl, by
    intro y hy y' hy' z z' hz hz' he
    obtain ⟨e,e'⟩ := hi y hy y' hy' _ (hb z hz) _ (hb z' hz') he
    exact ⟨e, hψ e'⟩⟩
  have hsub : F.box F.l ⊆ A := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := F.mem_box.mp hx
    exact (hA _).mpr ⟨y, hy, ψ z, hb z hz, rfl⟩
  have hp : ProperBox (F.box F.l) r 1 := by
    refine ⟨F.H, F.hf, F.l, F.φ, F.pos, fun _ => F.mem_box, ?_⟩
    simpa only [one_mul] using F.inj
  have hsum : A + F.box F.l ⊆ hf.toFinset + (B.points + B.points).image φ := by
    intro x hx
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩ := (hA _).mp hu
    obtain ⟨y',hy',z',hz',rfl⟩ := (hA _).mp (hsub hw)
    exact mem_add.mpr ⟨y+y', hf.mem_toFinset.mpr (H.add_mem hy hy'), φ (z+z'),
      mem_image_of_mem _ (add_mem_add hz hz'), by rw [map_add, add_add_add_comm]⟩
  have hcard : (A + F.box F.l).card ≤ (8*(d+1))^d * (F.box F.l).card := by
    refine (card_le_card hsum).trans (card_add_le.trans ?_)
    refine (Nat.mul_le_mul_left _ (card_image_le.trans hc)).trans_eq ?_
    rw [F.card_box le_rfl]
    exact mul_left_comm _ _ _
  obtain ⟨T,hcover,ht⟩ := pack_cover (A := A) hp
  refine ⟨T, r, F, rfl, hsub, hp, hcover, hr, ?_⟩
  have hpos : 0 < (F.box F.l).card :=
    card_pos.mpr ⟨0, F.mem_box.mpr ⟨0, F.H.zero_mem, 0, by simp, by simp⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hpos
  refine ht.trans ((Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by decide) hr)).trans_eq ?_)
  rw [show 24*(d+1) = 8*(d+1)*3 by ring, mul_pow (8*(d+1)) 3]
  exact mul_right_comm _ _ _

end Inner

/-- Inner-box lemma for a finite-rank free lattice. This includes rank
zero and bodies supported on a proper subspace. The input and output
parametrizations include the subgroup coordinate in the injectivity test. -/
theorem inner_box [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : Inner.Body L E) (φ : L →+ G) (H : AddSubgroup G) (hf : H.carrier.Finite)
    (A : Finset G) (hA : ∀ x, x ∈ A ↔ ∃ y ∈ H, ∃ z ∈ B.points, x = y + φ z)
    (hi : ∀ y ∈ H, ∀ y' ∈ H, ∀ z ∈ B.points, ∀ z' ∈ B.points,
      y + φ z = y' + φ z' → y = y' ∧ z = z') :
    let n := Module.finrank ℤ L
    ∃ (T : Finset G) (r : ℕ) (F : Frame G r), F.H = H ∧ F.box F.l ⊆ A ∧
      ProperBox (F.box F.l) r 1 ∧ Covers A T (F.box F.l) ∧ r ≤ n ∧
      T.card ≤ (24 * (n+1))^n := by
  intro n
  let e : Grid n ≃+ L := (Module.finBasis ℤ L).equivFun.symm.toAddEquiv
  let C : Finset (Grid n) := B.points.image e.symm
  have he (z : Grid n) : z ∈ C ↔ e z ∈ B.points := by
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      simpa using hw
    · intro hz
      exact mem_image.mpr ⟨e z, hz, e.symm_apply_apply z⟩
  let D : Inner.Body (Grid n) E := ⟨B.u.comp e.toAddMonoidHom, B.region,
    B.convex, B.zero, B.symm, C, fun z => (he z).trans (B.mem _)⟩
  apply Inner.grid_cover D (φ.comp e.toAddMonoidHom) H hf A
  · intro x
    rw [hA]
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      refine ⟨y, hy, e.symm z, (he _).mpr (by simpa using hz), ?_⟩
      change y + φ z = y + φ (e (e.symm z))
      rw [e.apply_symm_apply]
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact ⟨y, hy, e z, (he _).mp hz, rfl⟩
  · intro y hy y' hy' z hz z' hz' h
    obtain ⟨e₁,e₂⟩ := hi y hy y' hy' _ ((he _).mp hz) _ ((he _).mp hz') h
    exact ⟨e₁, e.injective e₂⟩

end Bukh.Rank
