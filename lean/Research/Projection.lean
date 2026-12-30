import Research.Rank
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Projection along relations. The group `L` is the old parameter lattice, `M`
its projection and `p` the projection map. The first part transports boxes
and counts progression elements. The last section constructs the orthogonal
projection and its separated ball.
-/

noncomputable section
namespace Bukh.Rank.Projection
open Finset
open scoped Classical

variable {L M G : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup G]
variable (H : AddSubgroup G) (φ : L →+ G) (p : L →+ M)

/-- Projecting away `ker p` absorbs all its images into the subgroup. -/
def enlarged : AddSubgroup G := H ⊔ p.ker.map φ

/-- The relative index counts the cosets of the original relation group
inside the kernel of the projection. -/
theorem enlarged_card :
    Nat.card (enlarged H φ p) = Nat.card H * (H.comap φ).relIndex p.ker := by
  have h := AddSubgroup.relIndex_mul_relIndex ⊥ H (H ⊔ p.ker.map φ) bot_le le_sup_left
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,
    AddSubgroup.relIndex_sup_left, ← AddSubgroup.relIndex_comap] at h
  exact h.symm

theorem enlarged_finite (hf : H.carrier.Finite) (hi : (H.comap φ).relIndex p.ker ≠ 0) :
    (enlarged H φ p).carrier.Finite := by
  let : Finite H := Set.finite_coe_iff.mpr hf
  apply Set.finite_coe_iff.mp
  change Finite (enlarged H φ p)
  apply Nat.finite_of_card_ne_zero
  rw [enlarged_card]
  exact mul_ne_zero Nat.card_pos.ne' hi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point in the real span of a group of relations can be brought
into a bounded region by subtracting a relation. Round the coefficients
in a fixed finite spanning family. -/
theorem bounded_remainder (K : AddSubgroup L) (u : L →+ E) :
    ∃ R : ℝ, ∀ x : E, x ∈ Submodule.span ℝ (u '' (K : Set L)) →
      ∃ y ∈ K, ‖x - u y‖ ≤ R := by
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ)
    (u '' (K : Set L))).mp (IsNoetherian.noetherian _)
  have hx (v : s) : ∃ z ∈ K, u z = (v : E) := hs v.property
  choose w hw hw' using hx
  refine ⟨∑ v : s, ‖(v : E)‖, ?_⟩
  intro x h
  rw [he, show (s : Set E) = Set.range (fun v : s => (v : E)) from Subtype.range_coe.symm] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  refine ⟨∑ v : s, ⌊c v⌋ • w v, K.sum_mem (fun v _ => K.zsmul_mem (hw v) _), ?_⟩
  rw [map_sum, ← hc, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro v _
  rw [map_zsmul, hw', ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul]
  change ‖Int.fract (c v)‖ * ‖(v : E)‖ ≤ _
  rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

/-- For a lattice (bounded sets have finite preimages), projecting away
a subspace spanned by relations gives finite relative index. -/
theorem index_of_span (u : L →+ E) (hd : ∀ R : ℝ, {x : L | ‖u x‖ ≤ R}.Finite)
    (hs : ∀ x ∈ p.ker, u x ∈ Submodule.span ℝ (u '' ((H.comap φ : AddSubgroup L) : Set L))) :
    (H.comap φ).relIndex p.ker ≠ 0 := by
  let f := (QuotientAddGroup.mk' H).comp φ
  have hk : H.comap φ = f.ker := by
    ext x
    exact (QuotientAddGroup.eq_zero_iff (N := H) (φ x)).symm
  obtain ⟨R, hR⟩ := bounded_remainder (H.comap φ) u
  have hf : (p.ker.map f).carrier.Finite := by
    refine ((hd R).image f).subset ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hz
    obtain ⟨y, hy, hxy⟩ := hR (u x) (hs x hx)
    rw [hk, AddMonoidHom.mem_ker] at hy
    exact ⟨x - y, by simpa only [Set.mem_ofPred_eq, map_sub] using hxy, by rw [map_sub, hy, sub_zero]⟩
  let : Finite (p.ker.map f) := Set.finite_coe_iff.mpr hf
  rw [hk, AddSubgroup.relIndex_ker]
  exact Nat.card_pos.ne'

/-- Membership in the enlarged subgroup is exactly a projected relation. -/
theorem mem_enlarged (x : L) :
    φ x ∈ enlarged H φ p ↔ p x ∈ (H.comap φ).map p := by
  constructor
  · intro hx
    obtain ⟨h, hh, a, ha, he⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp ha
    refine AddSubgroup.mem_map.mpr ⟨x - y, ?_, ?_⟩
    · rw [AddSubgroup.mem_comap, map_sub, ← he, add_sub_cancel_right]
      exact hh
    · rw [map_sub, AddMonoidHom.mem_ker.mp hy, sub_zero]
  · intro hx
    obtain ⟨y, hy, he⟩ := AddSubgroup.mem_map.mp hx
    refine AddSubgroup.mem_sup.mpr ⟨φ y, hy, φ (x - y), ?_, ?_⟩
    · exact AddSubgroup.mem_map.mpr ⟨x - y, AddMonoidHom.mem_ker.mpr
        (by rw [map_sub, he, sub_self]), rfl⟩
    · rw [map_sub, add_sub_cancel]

/-- The induced homomorphism after choosing an additive section has
relation group equal to the image of the old one. -/
theorem projected_kernel (s : M →+ L) (hs : Function.RightInverse s p) :
    (enlarged H φ p).comap (φ.comp s) = (H.comap φ).map p := by
  ext x
  rw [AddSubgroup.mem_comap, AddMonoidHom.comp_apply, mem_enlarged, hs x]

/-- A change of lift costs only an element of the enlarged subgroup. -/
theorem change_lift {x y : L} (he : p x = p y) {a : G} (ha : a ∈ H) :
    ∃ b ∈ enlarged H φ p, a + φ x = b + φ y := by
  refine ⟨a + φ (x - y), AddSubgroup.mem_sup.mpr ⟨a, ha, φ (x - y), ?_, rfl⟩, ?_⟩
  · exact AddSubgroup.mem_map.mpr ⟨x - y, AddMonoidHom.mem_ker.mpr
      (by rw [map_sub, he, sub_self]), rfl⟩
  · rw [map_sub, add_assoc, sub_add_cancel]

/-- No nonzero projected relation occurs as a difference of parameters. -/
def Separated (B : Finset M) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u - v ∈ (H.comap φ).map p → u = v

/-- A projection along a lattice-generated subspace is discrete. A vector
in the kernel can be subtracted to produce a bounded lift. -/
theorem projected_discrete (hp : Function.Surjective p) (u : L →+ E) (v : M →+ E)
    (hd : ∀ R : ℝ, {x : L | ‖u x‖ ≤ R}.Finite)
    (hs : ∀ x, u x - v (p x) ∈ Submodule.span ℝ (u '' (p.ker : Set L)))
    (R : ℝ) : {y : M | ‖v y‖ ≤ R}.Finite := by
  obtain ⟨C, hC⟩ := bounded_remainder p.ker u
  refine ((hd (R + C)).image p).subset ?_
  intro z hz
  obtain ⟨x, rfl⟩ := hp z
  obtain ⟨y, hy, hxy⟩ := hC _ (hs x)
  refine ⟨x - y, ?_, by rw [map_sub, AddMonoidHom.mem_ker.mp hy, sub_zero]⟩
  change ‖u (x - y)‖ ≤ R + C
  rw [map_sub, show u x - u y = v (p x) + (u x - v (p x) - u y) by
    rw [← add_sub_assoc, add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add hz hxy)

/-- Build the projected ball after all short projected relations
have been removed. Here `u` and `v` give the old and new coordinates
in the same ambient space. -/
theorem projected_ball (hp : Function.Surjective p) (u : L →+ E) (v : M →+ E)
    (hd : ∀ R : ℝ, {x : L | ‖u x‖ ≤ R}.Finite)
    (hs : ∀ x, u x - v (p x) ∈ Submodule.span ℝ (u '' (↑(H.comap φ ⊓ p.ker) : Set L)))
    (R : ℝ) (hshort : ∀ x ∈ H.comap φ, ‖v (p x)‖ ≤ 2 * R → p x = 0) :
    (H.comap φ).relIndex p.ker ≠ 0 ∧
      ∃ B : Finset M, (∀ y, y ∈ B ↔ ‖v y‖ ≤ R) ∧ Separated H φ p B := by
  constructor
  · apply index_of_span H φ p u hd
    intro x hx
    have h := hs x
    rw [AddMonoidHom.mem_ker.mp hx, map_zero, sub_zero] at h
    exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr inf_le_left)) h
  · have hf := projected_discrete p hp u v hd (fun x => Submodule.span_mono
      (Set.image_mono (SetLike.coe_subset_coe.mpr inf_le_right)) (hs x)) R
    refine ⟨hf.toFinset, fun _ => hf.mem_toFinset, ?_⟩
    intro y hy z hz hm
    obtain ⟨x, hx, he⟩ := AddSubgroup.mem_map.mp hm
    apply sub_eq_zero.mp
    rw [← he]
    apply hshort x hx
    rw [he, map_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf.mem_toFinset.mp hy) (hf.mem_toFinset.mp hz))

/-- On a separated window, even an arbitrary choice of one lift per
parameter gives unique representatives, including subgroup entries. -/
theorem projected_injective {B : Finset M} (hB : Separated H φ p B)
    {x y : L} (hx : p x ∈ B) (hy : p y ∈ B)
    {a b : G} (ha : a ∈ enlarged H φ p) (hb : b ∈ enlarged H φ p)
    (he : a + φ x = b + φ y) : p x = p y := by
  apply hB _ hx _ hy
  rw [← map_sub, ← mem_enlarged, map_sub, show φ x - φ y = b - a by
    rw [sub_eq_sub_iff_add_eq_add]; simpa only [add_comm] using he]
  exact (enlarged H φ p).sub_mem hb ha

/-- Count the entire progression over a separated window. The membership
formula includes every lift of every point, even for infinite `ker p`. -/
theorem projected_window (hf : H.carrier.Finite) (hi : (H.comap φ).relIndex p.ker ≠ 0)
    (hp : Function.Surjective p) {B : Finset M} (hB : Separated H φ p B) :
    ∃ P : Finset G,
      (∀ x, x ∈ P ↔ ∃ a ∈ H, ∃ z : L, p z ∈ B ∧ x = a + φ z) ∧
      P.card = Nat.card H * (H.comap φ).relIndex p.ker * B.card := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have hf' := enlarged_finite H φ p hf hi
  let f : G × M → G := fun w => w.1 + φ (s w.2)
  refine ⟨(hf'.toFinset ×ˢ B).image f, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨a, u⟩, h, rfl⟩ := mem_image.mp hx
      obtain ⟨ha, hu⟩ := mem_product.mp h
      obtain ⟨b, hb, c, hc, he⟩ := AddSubgroup.mem_sup.mp (hf'.mem_toFinset.mp ha)
      obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hc
      refine ⟨b, hb, z + s u, ?_, ?_⟩
      · rw [map_add, AddMonoidHom.mem_ker.mp hz, zero_add, hs u]
        exact hu
      · change a + φ (s u) = _
        change b + φ z = a at he
        rw [← he, map_add, add_assoc]
    · rintro ⟨a, ha, z, hz, rfl⟩
      obtain ⟨b, hb, he⟩ := change_lift H φ p (hs (p z)).symm ha
      exact mem_image.mpr ⟨(b, p z), mem_product.mpr ⟨hf'.mem_toFinset.mpr hb, hz⟩, he.symm⟩
  · have hc : hf'.toFinset.card = Nat.card (enlarged H φ p) := by
      change _ = Nat.card (enlarged H φ p).carrier
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset hf'.toFinset, hf'.coe_toFinset]
    rw [card_image_iff.mpr, card_product, hc, enlarged_card]
    rintro ⟨a,u⟩ hau ⟨b,v⟩ hbv he
    obtain ⟨ha, hu⟩ := mem_product.mp hau
    obtain ⟨hb, hv⟩ := mem_product.mp hbv
    change a + φ (s u) = b + φ (s v) at he
    have huv := projected_injective H φ p hB (x := s u) (y := s v)
      (by rw [hs u]; exact hu) (by rw [hs v]; exact hv)
      (hf'.mem_toFinset.mp ha) (hf'.mem_toFinset.mp hb) he
    rw [hs u, hs v] at huv
    subst v
    exact Prod.ext (add_right_cancel he) rfl

/-- Transfer an inner box and its translates from the projected lattice.
The projected window `B` is separated, and the slightly more general
dilated parameter box must also fit in `B`. The resulting family covers
the images of *all* points projecting into `B`, with the exact size of
the box and no increase in the number of translates. -/
theorem projected_box (hf : H.carrier.Finite) (hi : (H.comap φ).relIndex p.ker ≠ 0)
    (hp : Function.Surjective p) {B C X : Finset M} (hB : Separated H φ p B)
    (hc : Covers B X C) {d m : ℕ} (hm : 1 ≤ m) (l : Fin d → ℕ) (hl : ∀ i, 0 < l i)
    (ψ : Grid d →+ M) (hψ : Function.Injective ψ)
    (hC : ∀ u, u ∈ C ↔ ∃ z : Grid d, (∀ i, (z i).natAbs ≤ l i) ∧ u = ψ z)
    (hfit : ∀ z : Grid d, (∀ i, (z i).natAbs ≤ m * l i) → ψ z ∈ B) :
    ∃ T P : Finset G, ProperBox P d m ∧ T.card ≤ X.card ∧
      P.card = Nat.card H * (H.comap φ).relIndex p.ker * C.card ∧
      ∀ a ∈ H, ∀ z : L, p z ∈ B → ∃ t ∈ T, ∃ y ∈ P, a + φ z = t + y := by
  have hCB : C ⊆ B := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := (hC u).mp hu
    exact hfit z (fun i => (hz i).trans (Nat.le_mul_of_pos_left _ hm))
  have hsep : Separated H φ p C := fun x hx y hy => hB x (hCB hx) y (hCB hy)
  obtain ⟨P, hP, hcard⟩ := projected_window H φ p hf hi hp hsep
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  refine ⟨X.image (fun x => φ (s x)), P, ?_, card_image_le, hcard, ?_⟩
  · obtain ⟨f, h⟩ := Module.projective_lifting_property p.toIntLinearMap ψ.toIntLinearMap hp
    have hπ (z : Grid d) : p (f z) = ψ z := LinearMap.congr_fun h z
    refine ⟨enlarged H φ p, enlarged_finite H φ p hf hi, l, φ.comp f.toAddMonoidHom,
      hl, ?_, ?_⟩
    · intro x
      rw [hP]
      constructor
      · rintro ⟨a, ha, u, hu, rfl⟩
        obtain ⟨z, hz, he⟩ := (hC _).mp hu
        obtain ⟨b, hb, eq⟩ := change_lift H φ p (he.trans (hπ z).symm) ha
        exact ⟨b, hb, z, hz, eq⟩
      · rintro ⟨a, ha, z, hz, rfl⟩
        obtain ⟨b, hb, c, hc', he⟩ := AddSubgroup.mem_sup.mp ha
        obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.mp hc'
        refine ⟨b, hb, u + f z, ?_, ?_⟩
        · rw [map_add, AddMonoidHom.mem_ker.mp hu, zero_add, hπ]
          exact (hC _).mpr ⟨z, hz, rfl⟩
        · change a + φ (f z) = _
          rw [← he, map_add, add_assoc]
    · intro a ha b hb z w hz hw he
      have hzw := projected_injective H φ p hB (x := f z) (y := f w)
        (by rw [hπ]; exact hfit z hz) (by rw [hπ]; exact hfit w hw) ha hb he
      rw [hπ, hπ] at hzw
      have := hψ hzw
      subst w
      exact ⟨add_right_cancel he, rfl⟩
  · intro a ha z hz
    obtain ⟨x, hx, u, hu, he⟩ := hc _ hz
    refine ⟨φ (s x), mem_image_of_mem _ hx, a + φ (z - s x), ?_, ?_⟩
    · apply (hP _).mpr
      refine ⟨a, ha, z - s x, ?_, rfl⟩
      rw [map_sub, hs x, he, add_sub_cancel_left]
      exact hu
    · rw [map_sub, add_left_comm, add_sub_cancel]

section Orthogonal
open scoped InnerProductSpace
open Module

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Orthogonal projection of the old lattice onto the complement of `V`. -/
def project (u : L →+ F) (V : Submodule ℝ F) : L →+ F :=
  Vᗮ.starProjection.toLinearMap.toAddMonoidHom.comp u

theorem project_zero_iff {u : L →+ F} {V : Submodule ℝ F} {x : L} :
    project u V x = 0 ↔ u x ∈ V := by
  change Vᗮ.starProjection (u x) = 0 ↔ _
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

theorem project_mono {u : L →+ F} {V W : Submodule ℝ F} (h : V ≤ W) (x : L) :
    ‖project u W x‖ ≤ ‖project u V x‖ := by
  have he : Wᗮ.starProjection (Vᗮ.starProjection (u x)) = Wᗮ.starProjection (u x) :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
      (Submodule.orthogonal_le h)) (u x)
  change ‖Wᗮ.starProjection (u x)‖ ≤ _
  rw [← he]
  exact Wᗮ.norm_starProjection_apply_le _

/-- Each enlargement adjoins one independent relation of projected
length at most `2 * R`. Keep the chain so that any one-step estimate
on the cost of adjoining that relation can be iterated. -/
inductive Extensions (K : AddSubgroup L) (u : L →+ F) (R : ℝ) (V : Submodule ℝ F) :
    Submodule ℝ F → ℕ → Prop
  | start : Extensions K u R V V 0
  | step {W : Submodule ℝ F} {n : ℕ} (prev : Extensions K u R V W n)
      (x : L) (hx : x ∈ K) (hne : u x ∉ W) (hshort : ‖project u W x‖ ≤ 2 * R) :
      Extensions K u R V (W ⊔ Submodule.span ℝ {u x}) (n + 1)

variable {K : AddSubgroup L} {u : L →+ F} {V W : Submodule ℝ F} {R : ℝ} {n : ℕ}

theorem Extensions.dimension (hs : Extensions K u R V W n) :
    V ≤ W ∧ finrank ℝ W = finrank ℝ V + n := by
  induction hs with
  | start => exact ⟨le_rfl, rfl⟩
  | step _ _ _ hne _ ih =>
    exact ⟨ih.1.trans le_sup_left, by rw [Submodule.finrank_sup_span_singleton hne,
      ih.2, Nat.add_assoc]⟩

/-- The subspace is spanned by the relations it contains. -/
def Generated (K : AddSubgroup L) (u : L →+ F) (V : Submodule ℝ F) : Prop :=
  V ≤ Submodule.span ℝ (u '' {x : L | x ∈ K ∧ u x ∈ V})

theorem Extensions.generated (hs : Extensions K u R V W n) (hV : Generated K u V) :
    Generated K u W := by
  induction hs with
  | start => exact hV
  | @step U _ _ x hx _ _ ih =>
    unfold Generated at *
    refine sup_le (ih.trans (Submodule.span_mono (Set.image_mono ?_))) ?_
    · exact fun _ hz => ⟨hz.1, (le_sup_left : U ≤ U ⊔ Submodule.span ℝ {u x}) hz.2⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Submodule.subset_span ⟨x, ⟨hx, (le_sup_right :
        Submodule.span ℝ {u x} ≤ U ⊔ _) (Submodule.mem_span_singleton_self _)⟩, rfl⟩

/-- Stop when every projected relation in the ball of radius `2 * R`
is zero. The chain length is exactly the dimension increase. -/
theorem clear_short (K : AddSubgroup L) (u : L →+ F) (R : ℝ) (V : Submodule ℝ F) :
    ∃ W n, Extensions K u R V W n ∧
      ∀ x ∈ K, ‖project u W x‖ ≤ 2 * R → project u W x = 0 := by
  let P := fun n => ∃ W, Extensions K u R V W n
  let m := Nat.findGreatest P (finrank ℝ F)
  have h : P m := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from ⟨V, .start⟩)
  obtain ⟨W, hw⟩ := h
  refine ⟨W, m, hw, ?_⟩
  intro x hx hs
  by_contra he
  have hn := mt project_zero_iff.mpr he
  have hstep := hw.step x hx hn hs
  have hbound := (W ⊔ Submodule.span ℝ {u x}).finrank_le
  rw [hstep.dimension.2] at hbound
  have hle : m + 1 ≤ finrank ℝ F := by omega
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) hle ⟨_, hstep⟩

/-- Project a lattice along a subspace generated by relations, extending it
until the projected ball is proper. The dimension drop, index, ball and
progression are explicit. The final inclusion also applies to lifts outside
the original box. Bounding the size and finding an inner integer
box remain separate from this construction. -/
theorem project_relations (hf : H.carrier.Finite) (u : L →+ F)
    (hd : ∀ R : ℝ, {x : L | ‖u x‖ ≤ R}.Finite)
    {V : Submodule ℝ F} (hV : Generated (H.comap φ) u V) (R : ℝ) :
    ∃ (W : Submodule ℝ F) (n : ℕ) (B : Finset (project u W).range) (P : Finset G),
      Extensions (H.comap φ) u R V W n ∧ V ≤ W ∧
      finrank ℝ Wᗮ + n = finrank ℝ F - finrank ℝ V ∧
      (H.comap φ).relIndex (project u W).ker ≠ 0 ∧
      (∀ y, y ∈ B ↔ ‖(y : F)‖ ≤ R) ∧ Separated H φ (project u W).rangeRestrict B ∧
      P.card = Nat.card H * (H.comap φ).relIndex (project u W).ker * B.card ∧
      (∀ a, a ∈ P ↔ ∃ b ∈ H, ∃ z : L, ‖project u W z‖ ≤ R ∧ a = b + φ z) ∧
      ∀ b ∈ H, ∀ z : L, ‖project u V z‖ ≤ R → b + φ z ∈ P := by
  obtain ⟨W, n, hw, hclear⟩ := clear_short (H.comap φ) u R V
  let q := project u W
  have hspan (x : L) : u x - q.range.subtype (q.rangeRestrict x) ∈
      Submodule.span ℝ (u '' (↑(H.comap φ ⊓ q.rangeRestrict.ker) : Set L)) := by
    rw [AddMonoidHom.ker_rangeRestrict]
    have hx : u x - q x ∈ W := by
      rw [← W.orthogonal_orthogonal]
      exact Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) _
    refine Submodule.span_mono (Set.image_mono ?_) (hw.generated hV hx)
    intro y hy
    exact ⟨hy.1, AddMonoidHom.mem_ker.mpr (project_zero_iff.mpr hy.2)⟩
  have hs (x : L) (hx : x ∈ H.comap φ)
      (h : ‖q.range.subtype (q.rangeRestrict x)‖ ≤ 2 * R) : q.rangeRestrict x = 0 :=
    Subtype.ext (hclear x hx h)
  obtain ⟨hi, B, hb, hsep⟩ := projected_ball H φ q.rangeRestrict q.rangeRestrict_surjective
    u q.range.subtype hd hspan R hs
  obtain ⟨P, hP, hc⟩ := projected_window H φ q.rangeRestrict hf hi
    q.rangeRestrict_surjective hsep
  rw [AddMonoidHom.ker_rangeRestrict] at hi hc
  refine ⟨W, n, B, P, hw, hw.dimension.1, ?_, hi, hb, hsep, hc, ?_, ?_⟩
  · have hdim := W.finrank_add_finrank_orthogonal
    rw [hw.dimension.2] at hdim
    omega
  · intro a
    simp only [hP, hb]
    rfl
  · intro b hb' z hz
    exact (hP _).mpr ⟨b, hb', z, (hb _).mpr ((project_mono hw.dimension.1 z).trans hz), rfl⟩

end Orthogonal
end Bukh.Rank.Projection
