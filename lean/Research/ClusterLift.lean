import Research.MeshCoordinates
import Research.Relation

/-! Subtract one fixed mesh lift before decomposing in the relation span
and its orthogonal complement. No choice of angles modulo one is made
after taking the difference. -/
noncomputable section
namespace Bukh.Rank.Moving

open Finset Module InnerProductSpace Real Bukh.Rank.Dual
open scoped Classical InnerProductSpace

variable {G : Type} [AddCommGroup G] {r s d q : ℕ} {A T B : Finset G} {w v δ : ℝ}

/-- Pass to coordinates relative to the same lift in every piece. -/
theorem split_mesh (F : Frame G r) (β : Basis (Fin s) ℝ (relSpace F))
    (e : OrthonormalBasis (Fin d) ℝ (relSpace F)ᗮ)
    (ι : Fin s ⊕ Fin d ≃ Fin r) (m : ℕ) (hm : 0 < m)
    (g : G) (p₀ : Grid r × F.H)
    (hl : ∀ a ∈ B, ∃ p : Grid r × F.H, a = g + psi F p ∧
      (∀ i : Fin s, q ≤ i.val →
        |meshCoord F β e ι m p (ι (.inl i)) - meshCoord F β e ι m p₀ (ι (.inl i))| ≤
          2*m*(4*√r*‖β i‖)) ∧
      (∀ i : Fin d,
        |meshCoord F β e ι m p (ι (.inr i)) - meshCoord F β e ι m p₀ (ι (.inr i))| ≤
          2*m*(4*√r))) :
    ∃ (y : G → Grid r) (z : G → relSpace F) (u : G → (relSpace F)ᗮ),
      (∀ a ∈ B, a - (g + psi F p₀) - F.φ (y a) ∈ F.H) ∧
      (∀ a ∈ B, Projection.coords F (y a) = (z a).val + (u a).val) ∧
      (∀ a ∈ B, ∀ i : Fin s, q ≤ i.val → |⟪z a, β i⟫_ℝ| ≤ 4 * √r * ‖β i‖) ∧
      ∀ a ∈ B, ∀ i, |⟪e i, u a⟫_ℝ| ≤ 4 * √r := by
  choose! p hp using hl
  let y (a : G) := (p a - p₀).1
  let z (a : G) := (relSpace F).orthogonalProjectionOnto (Projection.coords F (y a))
  let u (a : G) := (relSpace F)ᗮ.orthogonalProjectionOnto (Projection.coords F (y a))
  have hm' : 0 < 2*(m:ℝ) := by positivity
  refine ⟨y,z,u,?_,?_,?_,?_⟩
  · intro a h
    have he : a - (g + psi F p₀) = psi F (p a - p₀) := by
      conv_lhs => rw [(hp a h).1]
      rw [map_sub,add_sub_add_left_eq_sub]
    rw [he]
    change (p a - p₀).2.val + F.φ (y a) - F.φ (y a) ∈ F.H
    rw [add_sub_cancel_right]
    exact (p a - p₀).2.property
  · intro a _
    exact ((relSpace F).starProjection_add_starProjection_orthogonal _).symm
  · intro a h i hi
    have he := (hp a h).2.1 i hi
    rw [← Pi.sub_apply, ← map_sub, meshCoord_left,abs_mul,abs_of_pos hm'] at he
    unfold z
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact le_of_mul_le_mul_left he hm'
  · intro a h i
    have he := (hp a h).2.2 i
    rw [← Pi.sub_apply, ← map_sub, meshCoord_right,abs_mul,abs_of_pos hm'] at he
    unfold u
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact le_of_mul_le_mul_left he hm'

/-- The marked prefix estimate in the mesh coordinates. -/
theorem cluster_lift (F : Frame G r) (hr : 1 ≤ r) (hq : q ≤ s)
    (x β : Basis (Fin s) ℝ (relSpace F)) (e : OrthonormalBasis (Fin d) ℝ (relSpace F)ᗮ)
    (ι : Fin s ⊕ Fin d ≃ Fin r) (m : ℕ) (hm : 0 < m)
    (hx : Greedy (relLattice F) x)
    (hβ : Submodule.span ℤ (Set.range β) = dual (relLattice F))
    (hd : ∀ J : Finset (Fin s), (∏ i ∈ J, ‖x i‖ * ‖β i‖) ≤
      (s : ℝ) ^ J.card * ((s : ℝ) + 1)^(2*s)) (hs : s + d ≤ r)
    (hb : B.Nonempty) (ha : B ⊆ A) (g : G) (p₀ : Grid r × F.H)
    (hl : ∀ a ∈ B, ∃ p : Grid r × F.H, a = g + psi F p ∧
      (∀ i : Fin s, q ≤ i.val →
        |meshCoord F β e ι m p (ι (.inl i)) - meshCoord F β e ι m p₀ (ι (.inl i))| ≤
          2*m*(4*√r*‖β i‖)) ∧
      (∀ i : Fin d,
        |meshCoord F β e ι m p (ι (.inr i)) - meshCoord F β e ι m p₀ (ι (.inr i))| ≤
          2*m*(4*√r)))
    (hc : log ((rounded β (initial s q) : ℝ) * Projection.projectionFactor r) ≤ w + δ)
    (hcount : log ((11 * ((r : ℝ) + 1))^s * ((s : ℝ) + 1)^(3*s) *
      (8*((r:ℝ)+1)+1)^d * boxFactor r) + log A.card - log B.card ≤ log T.card - v + δ) :
    Cluster A T (F.box F.l) r q w v δ := by
  obtain ⟨y,z,u,hy,hz,hh,hu⟩ := split_mesh F β e ι m hm g p₀ hl
  exact cluster_of_lifts F hr hq x β e hx hβ hd hs hb ha
    (g + psi F p₀) y z u 0 hy (by simpa only [zero_add] using hz) hh hu hc hcount

end Bukh.Rank.Moving
