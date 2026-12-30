import Research.Dual

/-! The first coordinates describe the circle factors, with period 2m.
The orthogonal coordinates do not change along a relation. -/
noncomputable section
namespace Bukh.Rank.Moving

open Finset Module InnerProductSpace
open scoped Classical InnerProductSpace

variable {G : Type} [AddCommGroup G] {r s d : ℕ}

def circles (ι : Fin s ⊕ Fin d ≃ Fin r) : Finset (Fin r) :=
  univ.image fun i => ι (Sum.inl i)

@[simp] lemma circles_left (ι : Fin s ⊕ Fin d ≃ Fin r) (i : Fin s) :
    ι (Sum.inl i) ∈ circles ι :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

@[simp] lemma circles_right (ι : Fin s ⊕ Fin d ≃ Fin r) (i : Fin d) :
    ι (Sum.inr i) ∉ circles ι := by
  simp [circles]

variable (F : Frame G r) (β : Basis (Fin s) ℝ (Dual.relSpace F))
    (e : OrthonormalBasis (Fin d) ℝ (Dual.relSpace F)ᗮ)
    (ι : Fin s ⊕ Fin d ≃ Fin r) (m : ℕ)

/-- Express the angular and real coordinates in mesh units, in any order. -/
def meshCoord : Grid r × F.H →+ (Fin r → ℝ) :=
  AddMonoidHom.mk' (fun p i => 2*(m:ℝ) * Sum.elim (Dual.angle F β p)
    (fun j => ⟪(e j).val, Projection.coords F p.1⟫_ℝ) (ι.symm i)) (by
      intro p q
      ext i
      obtain ⟨j,rfl⟩ := ι.surjective i
      cases j <;> simp [inner_add_right, mul_add])

@[simp] lemma meshCoord_left (p : Grid r × F.H) (i : Fin s) :
    meshCoord F β e ι m p (ι (Sum.inl i)) = 2*(m:ℝ) * Dual.angle F β p i := by
  simp [meshCoord]

@[simp] lemma meshCoord_right (p : Grid r × F.H) (i : Fin d) :
    meshCoord F β e ι m p (ι (Sum.inr i)) =
      2*(m:ℝ) * ⟪(e i).val, Projection.coords F p.1⟫_ℝ := by
  simp [meshCoord]

private lemma real_zero {p : Grid r × F.H} (hp : p ∈ (Dual.psi F).ker) (i : Fin d) :
    meshCoord F β e ι m p (ι (Sum.inr i)) = 0 := by
  have h : Projection.coords F p.1 ∈ Dual.relSpace F :=
    Submodule.subset_span (show Projection.coords F p.1 ∈ Dual.relGroup F from
      (Dual.kernel_map F).1 hp)
  rw [meshCoord_right, real_inner_comm,
    (Submodule.mem_orthogonal _ _).mp (e i).property _ h, mul_zero]

/-- The kernel maps precisely onto integral period shifts, and injectively.
The onto statement holds jointly across all circle coordinates. -/
theorem mesh_kernel (hm : 0 < m)
    (hβ : Submodule.span ℤ (Set.range β) = Dual.dual (Dual.relLattice F))
    (hbij : Set.BijOn (Dual.coords β) (Dual.relLattice F : Set _) Set.univ) :
    (∀ k : Grid r, ∃ p ∈ (Dual.psi F).ker, ∀ i, meshCoord F β e ι m p i =
      if i ∈ circles ι then 2*(m:ℝ)*(k i:ℝ) else 0) ∧
    (∀ p ∈ (Dual.psi F).ker, ∀ i, ∃ a : ℤ, meshCoord F β e ι m p i =
      if i ∈ circles ι then 2*(m:ℝ)*(a:ℝ) else 0) ∧
    (∀ p ∈ (Dual.psi F).ker, meshCoord F β e ι m p = 0 → p = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    obtain ⟨p,⟨hp,he⟩,_⟩ := Dual.angle_shifts F β hβ hbij (fun i => k (ι (Sum.inl i)))
    refine ⟨p,hp,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := ι.surjective j
    cases i with
    | inl i => rw [if_pos (circles_left _ _), meshCoord_left, he]
    | inr i => rw [if_neg (circles_right _ _)]; exact real_zero F β e ι m hp i
  · intro p hp j
    obtain ⟨i,rfl⟩ := ι.surjective j
    cases i with
    | inl i =>
      obtain ⟨a,ha⟩ := Dual.angle_integral F β hβ hp i
      exact ⟨a,by rw [if_pos (circles_left _ _), meshCoord_left, ha]⟩
    | inr i =>
      exact ⟨0,by rw [if_neg (circles_right _ _)]; exact real_zero F β e ι m hp i⟩
  · intro p hp he
    apply (Dual.angle_shifts F β hβ hbij 0).unique
    · refine ⟨hp,?_⟩
      intro i
      have h := congrFun he (ι (Sum.inl i))
      rw [meshCoord_left,Pi.zero_apply] at h
      simpa only [Pi.zero_apply, Int.cast_zero] using
        (mul_eq_zero.mp h).resolve_left (by positivity)
    · exact ⟨(Dual.psi F).ker.zero_mem,by simp⟩

end Bukh.Rank.Moving
