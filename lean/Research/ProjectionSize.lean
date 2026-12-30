import Research.Projection
import Research.Shrink
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
Count a projected progression by lifting one direction at a time. A relation
of projected length at most `k * D` costs a factor of `k` in the count if
the radius may grow by `D`. Thus the short relations adjoined in
`project_relations` cost no multiplicative factor. This argument uses no
lattice determinant estimate.
-/

noncomputable section
namespace Bukh.Rank.Projection
open Finset Module
open scoped Classical InnerProductSpace

variable {L G F : Type} [AddCommGroup L] [AddCommGroup G]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A bound valid for balls with arbitrary centres in the ambient space.
At intermediate stages the centres need not be lattice points. -/
def BallCount (H : AddSubgroup G) (φ : L →+ G) (u : L →+ F) (V : Submodule ℝ F)
    (R : ℝ) (N : ℕ) : Prop :=
  ∀ b : F, ∃ P : Finset G, P.card ≤ N ∧
    ∀ a ∈ H, ∀ z : L, ‖project u V z - b‖ ≤ R → a + φ z ∈ P

variable {H : AddSubgroup G} {φ : L →+ G} {u : L →+ F} {V W : Submodule ℝ F}
variable {R D : ℝ} {k N c n : ℕ}

private lemma decompose (u : L →+ F) (V : Submodule ℝ F) (x z : L) :
    ∃ t : ℝ, project u V z =
      project u (V ⊔ Submodule.span ℝ {u x}) z + t • project u V x := by
  let W := V ⊔ Submodule.span ℝ {u x}
  have hw : u z - project u W z ∈ W := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) (u z)
    rw [W.orthogonal_orthogonal] at h
    exact h
  obtain ⟨a, ha, v, hv, he⟩ := Submodule.mem_sup.mp hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h₁ : Vᗮ.starProjection a = 0 :=
    (Vᗮ.starProjection_apply_eq_zero_iff).mpr (V.le_orthogonal_orthogonal ha)
  have h₂ : Vᗮ.starProjection (project u W z) = project u W z :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.orthogonal_le (show V ≤ W from le_sup_left)
        (Wᗮ.starProjection_apply_mem (u z)))
  have e := congrArg Vᗮ.starProjection he
  rw [map_add, h₁, zero_add, map_smul, map_sub, h₂] at e
  exact ⟨t, (sub_eq_iff_eq_add.mp e.symm).trans (add_comm _ _)⟩

omit [FiniteDimensional ℝ F] in
private lemma segment {v : F} (hD : 0 ≤ D) (hk : 0 < k) (hv : ‖v‖ ≤ k * D)
    (t : ℝ) : ∃ j ∈ range k, ‖Int.fract t • v - ((j : ℝ) / k) • v‖ ≤ D := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 ≤ Int.fract t * k := mul_nonneg (Int.fract_nonneg _) hk'.le
  let j := ⌊Int.fract t * k⌋₊
  refine ⟨j, mem_range.mpr ((Nat.floor_lt ht).mpr (mul_lt_of_lt_one_left hk'
    (Int.fract_lt_one _))), ?_⟩
  have hj : (j : ℝ) / k ≤ Int.fract t := (div_le_iff₀ hk').mpr (Nat.floor_le ht)
  have hs : (Int.fract t - (j : ℝ) / k) * k ≤ 1 := by
    rw [sub_mul, div_mul_cancel₀ _ hk'.ne']
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hj)]
  refine (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hj)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hD hs

/-- After eliminating one relation, divide a fundamental interval in
its projected direction into `k` parts. Subtracting integer multiples
changes only the subgroup entry. -/
theorem BallCount.step (hc : BallCount H φ u V (R + D) N)
    {x : L} (hx : x ∈ H.comap φ) (hD : 0 ≤ D) (hk : 0 < k)
    (hlen : ‖project u V x‖ ≤ k * D) :
    BallCount H φ u (V ⊔ Submodule.span ℝ {u x}) R (k * N) := by
  intro b
  choose P hP hcover using hc
  let center := fun j : ℕ => b + ((j : ℝ) / k) • project u V x
  refine ⟨(range k).biUnion (fun j => P (center j)), ?_, ?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j ∈ range k, N := sum_le_sum (fun j _ => hP (center j))
      _ = _ := by simp
  · intro a ha z hz
    obtain ⟨t, ht⟩ := decompose u V x z
    obtain ⟨j, hj, hseg⟩ := segment hD hk hlen t
    refine mem_biUnion.mpr ⟨j, hj, ?_⟩
    have ha' : a + ⌊t⌋ • φ x ∈ H := H.add_mem ha (H.zsmul_mem hx _)
    have he : a + φ z = a + ⌊t⌋ • φ x + φ (z - ⌊t⌋ • x) := by
      rw [map_sub, map_zsmul, add_assoc, add_sub_cancel]
    rw [he]
    apply hcover _ _ ha'
    rw [map_sub, map_zsmul, ht, add_sub_assoc, ← Int.cast_smul_eq_zsmul ℝ,
      ← sub_smul]
    unfold center
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hz hseg)

/-- A flag of independent relations with explicit integer costs. Each
cost `k` may be any positive integer with projected height at most `k * D`.
The final parameter is their product. -/
inductive Flag (K : AddSubgroup L) (u : L →+ F) (D : ℝ) :
    Submodule ℝ F → ℕ → Prop
  | start : Flag K u D ⊥ 1
  | step {V : Submodule ℝ F} {c : ℕ} (prev : Flag K u D V c)
      (x : L) (hx : x ∈ K) (hne : u x ∉ V) (k : ℕ) (hk : 0 < k)
      (hlen : ‖project u V x‖ ≤ k * D) :
      Flag K u D (V ⊔ Submodule.span ℝ {u x}) (k * c)

variable {K : AddSubgroup L}

theorem Flag.generated (hf : Flag K u D V c) : Generated K u V := by
  induction hf with
  | start => exact bot_le
  | @step U _ _ x hx hne k _ hlen ih =>
    have h : Extensions K u (k * D / 2) U (U ⊔ Submodule.span ℝ {u x}) 1 :=
      .step .start x hx hne (by linarith)
    exact h.generated ih

theorem Extensions.flag (he : Extensions K u R V W n) (hf : Flag K u (2 * R) V c) :
    Flag K u (2 * R) W c := by
  induction he with
  | start => exact hf
  | step _ x hx hn hs ih =>
    simpa using ih.step x hx hn 1 (by decide) (by simpa using hs)

theorem Flag.count (hf : Flag (H.comap φ) u D V c) (hD : 0 ≤ D)
    (hc : BallCount H φ u ⊥ (R + finrank ℝ V * D) N) :
    BallCount H φ u V R (c * N) := by
  induction hf generalizing R with
  | start => simpa using hc
  | step _ x hx hn k hk hl ih =>
    rw [Submodule.finrank_sup_span_singleton hn, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * D), ← add_assoc] at hc
    rw [mul_assoc]
    exact (ih hc).step hx hD hk hl

section Grid
variable {r : ℕ} (f : Frame G r)

/-- Integer box coordinates in units of the old radii. -/
def coords : Grid r →+ EuclideanSpace ℝ (Fin r) :=
  AddMonoidHom.mk' (fun z => WithLp.toLp 2 (fun i => (z i : ℝ) / f.l i)) (by
    intro z w
    apply PiLp.ext
    intro i
    change ((z i + w i : ℤ) : ℝ) / f.l i = (z i : ℝ) / f.l i + (w i : ℝ) / f.l i
    rw [Int.cast_add, add_div])

private lemma coord_le {z : Grid r} (i : Fin r) {m : ℕ} :
    ‖(coords f z).ofLp i‖ ≤ (m : ℝ) ↔ (z i).natAbs ≤ m * f.l i := by
  have hi : 0 < (f.l i : ℝ) := by exact_mod_cast f.pos i
  change ‖(z i : ℝ) / f.l i‖ ≤ _ ↔ _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hi, div_le_iff₀ hi, ← Int.cast_abs,
    ← Int.natCast_natAbs]
  norm_cast

theorem coords_le {z : Grid r} (hz : ∀ i, (z i).natAbs ≤ f.l i) :
    ‖coords f z‖ ≤ Real.sqrt r := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin r, (1 : ℝ) ^ 2 := by
      refine sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      simpa using (coord_le f i (z := z) (m := 1)).mpr (by simpa using hz i)
    _ = _ := by simp

theorem coords_bounded {z : Grid r} {m : ℕ} (hz : ‖coords f z‖ ≤ (m : ℝ)) :
    ∀ i, (z i).natAbs ≤ m * f.l i :=
  fun i => (coord_le f i).mp ((PiLp.norm_apply_le _ _).trans hz)

theorem coords_discrete (R : ℝ) : {z : Grid r | ‖coords f z‖ ≤ R}.Finite := by
  refine (Set.Finite.pi' (fun i : Fin r =>
    Set.finite_Icc (-((⌈R⌉₊ * f.l i : ℕ) : ℤ)) ((⌈R⌉₊ * f.l i : ℕ) : ℤ))).subset ?_
  intro z hz i
  have h := coords_bounded f (le_trans hz (Nat.le_ceil R)) i
  rw [Set.mem_Icc]
  omega

/-- Properness excludes relations in the doubled parameter box, including
the boundary. -/
theorem relation_gap {z : Grid r} (hz : z ∈ f.H.comap f.φ) (hne : z ≠ 0) :
    2 < ‖coords f z‖ := by
  by_contra! h
  have h' := coords_bounded f (z := z) (m := 2) (by simpa using h)
  let v : Grid r := fun i => z i / 2
  have hv (i : Fin r) : (v i).natAbs ≤ f.l i := by
    have := h' i
    dsimp [v]
    omega
  have hw (i : Fin r) : ((v - z) i).natAbs ≤ f.l i := by
    have := h' i
    change (z i / 2 - z i).natAbs ≤ _
    omega
  have he : f.φ z + f.φ (v - z) = 0 + f.φ v := by rw [map_sub, add_sub_cancel, zero_add]
  have eq := (f.inj _ hz 0 f.H.zero_mem _ _ hw hv he).2
  exact hne (sub_eq_self.mp eq)

private lemma scaled_box_card {m : ℕ} (hm : 1 ≤ m) :
    (f.box fun i => m * f.l i).card ≤ m ^ r * (f.box f.l).card := by
  rw [f.card_box le_rfl]
  unfold Frame.box
  refine card_image_le.trans ?_
  rw [card_product, Fintype.card_piFinset, mul_left_comm (m ^ r)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ i : Fin r, m * (2 * f.l i + 1) := by
      apply prod_le_prod'
      intro i _
      dsimp only
      rw [Int.card_Icc, show m * (2 * f.l i + 1) = 2 * (m * f.l i) + m by ring]
      omega
    _ = _ := by rw [prod_mul_distrib]; simp

private lemma grid_count {m : ℕ} (hm : 1 ≤ m) (hr : 2 * R ≤ (m : ℝ)) :
    BallCount f.H f.φ (coords f) ⊥ R (m ^ r * (f.box f.l).card) := by
  have he (z : Grid r) : project (coords f) ⊥ z = coords f z := by
    change (⊥ : Submodule ℝ _)ᗮ.starProjection (coords f z) = _
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  intro b
  by_cases h : ∃ z : Grid r, ‖coords f z - b‖ ≤ R
  · obtain ⟨w, hw⟩ := h
    refine ⟨(f.box fun i => m * f.l i).image (fun x => x + f.φ w),
      card_image_le.trans (scaled_box_card f hm), ?_⟩
    intro a ha z hz
    rw [he] at hz
    have hzw : ‖coords f (z - w)‖ ≤ (m : ℝ) := by
      rw [map_sub, ← sub_sub_sub_cancel_right (coords f z) (coords f w) b]
      exact (norm_sub_le _ _).trans ((add_le_add hz hw).trans (by rwa [← two_mul]))
    refine mem_image.mpr ⟨a + f.φ (z - w), f.mem_box.mpr
      ⟨a, ha, z - w, coords_bounded f hzw, rfl⟩, ?_⟩
    rw [map_sub, add_assoc, sub_add_cancel]
  · exact ⟨∅, by simp, fun _ _ z hz => (h ⟨z, by rwa [← he]⟩).elim⟩

/-- One explicit dimension-dependent factor for the projection step. -/
def projectionFactor (r : ℕ) := (2 * (r + 1) * (1 + 2 * r)) ^ r

private lemma radius_bound (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    2 * (Real.sqrt r + finrank ℝ W * (2 * Real.sqrt r)) ≤
      ((2 * (r + 1) * (1 + 2 * r) : ℕ) : ℝ) := by
  have hW : (finrank ℝ W : ℝ) ≤ r := by
    exact_mod_cast (W.finrank_le.trans_eq finrank_euclideanSpace_fin)
  have hs : Real.sqrt r ≤ (r : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(show (0 : ℝ) ≤ r by positivity)]⟩
  push_cast
  calc
    _ = 2 * Real.sqrt r * (1 + 2 * (finrank ℝ W : ℝ)) := by ring
    _ ≤ _ := by gcongr

/-- The projection construction with a size bound for actual coset boxes.
The cost `c` records one positive integer per original relation, bounding
its projected height in units of twice the ball radius. The extra short
relations increase only the dimension-dependent factor. -/
theorem project_frame {V : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (hf : Flag (f.H.comap f.φ) (coords f) (2 * Real.sqrt r) V c) :
    ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (n : ℕ)
      (B : Finset (project (coords f) W).range) (P : Finset G),
      Extensions (f.H.comap f.φ) (coords f) (Real.sqrt r) V W n ∧
      finrank ℝ Wᗮ + n = r - finrank ℝ V ∧
      (f.H.comap f.φ).relIndex (project (coords f) W).ker ≠ 0 ∧
      (∀ y, y ∈ B ↔ ‖(y : EuclideanSpace ℝ (Fin r))‖ ≤ Real.sqrt r) ∧
      Separated f.H f.φ (project (coords f) W).rangeRestrict B ∧
      P.card = Nat.card f.H * (f.H.comap f.φ).relIndex (project (coords f) W).ker * B.card ∧
      P.card ≤ c * (projectionFactor r * (f.box f.l).card) ∧
      f.box f.l ⊆ P ∧
      (∀ a, a ∈ P ↔ ∃ b ∈ f.H, ∃ z : Grid r,
        ‖project (coords f) W z‖ ≤ Real.sqrt r ∧ a = b + f.φ z) ∧
      ∀ b ∈ f.H, ∀ z : Grid r, ‖project (coords f) V z‖ ≤ Real.sqrt r → b + f.φ z ∈ P := by
  obtain ⟨W,n,B,P,hs,_,hd,hi,hB,he,hc,hP,hcov⟩ :=
    project_relations f.H f.φ f.hf (coords f) (coords_discrete f) hf.generated (Real.sqrt r)
  rw [finrank_euclideanSpace_fin] at hd
  refine ⟨W,n,B,P,hs,hd,hi,hB,he,hc,?_,?_,hP,hcov⟩
  · have hcount := (hs.flag hf).count (R := Real.sqrt r) (by positivity)
      (grid_count f (Nat.succ_le_iff.mpr (by positivity)) (radius_bound W))
    obtain ⟨Q,hQ,hmem⟩ := hcount 0
    apply le_trans _ hQ
    apply card_le_card
    intro a ha
    obtain ⟨b,hb,z,hz,rfl⟩ := (hP a).mp ha
    exact hmem b hb z (by rwa [sub_zero])
  · intro a ha
    obtain ⟨b,hb,z,hz,rfl⟩ := f.mem_box.mp ha
    exact hcov b hb z ((Vᗮ.norm_starProjection_apply_le _).trans (coords_le f hz))

end Grid

/-- Use integer coordinates on the projected lattice. The integer rank
drops by at least the real dimension of the removed subspace because
it is generated by relations. -/
theorem projected_grid {r : ℕ} {u : Grid r →+ F} {K : AddSubgroup (Grid r)}
    (hV : Generated K u V) :
    ∃ d : ℕ, d + finrank ℝ V ≤ r ∧ Nonempty (Grid d ≃+ (project u V).range) := by
  let q := (project u V).toIntLinearMap
  let : Module.IsTorsionFree ℤ F := .trans ℝ
  have he : finrank ℤ q.range + finrank ℤ q.ker = r := by
    have h := congrArg Cardinal.toNat q.rank_range_add_rank_ker
    rw [Cardinal.toNat_add (rank_lt_aleph0 _ _) (rank_lt_aleph0 _ _)] at h
    exact h.trans (show finrank ℤ (Grid r) = r by rw [Module.finrank_pi, Fintype.card_fin])
  refine ⟨finrank ℤ q.range, ?_, ⟨(finBasis ℤ q.range).equivFun.symm.toAddEquiv⟩⟩
  let b := finBasis ℤ q.ker
  let f := u.toIntLinearMap.comp q.ker.subtype
  have hspan : V ≤ Submodule.span ℝ (Set.range (f ∘ b)) := by
    refine hV.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    have hx' : x ∈ q.ker := project_zero_iff.mpr hx
    apply Submodule.span_subset_span ℤ ℝ
    rw [Set.range_comp, ← LinearMap.map_span, b.span_eq]
    exact ⟨⟨x, hx'⟩, Submodule.mem_top, rfl⟩
  refine le_trans (Nat.add_le_add_left ?_ _) he.le
  exact (Submodule.finrank_mono hspan).trans
    ((finrank_range_le_card (R := ℝ) (f ∘ b)).trans_eq (Fintype.card_fin _))

/-- The projected ball in ordinary integer parameters. It is a proper
convex coset progression and contains the images of every short lift.
This is the input to the independent conversion from a ball to a box. -/
theorem project_grid_ball {r : ℕ} (f : Frame G r)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (hf : Flag (f.H.comap f.φ) (coords f) (2 * Real.sqrt r) V c) :
    ∃ (d : ℕ) (B : Finset (Grid d)) (v : Grid d →+ EuclideanSpace ℝ (Fin r))
      (H : AddSubgroup G) (hH : H.carrier.Finite) (ψ : Grid d →+ G),
      d + finrank ℝ V ≤ r ∧ (∀ y, y ∈ B ↔ ‖v y‖ ≤ Real.sqrt r) ∧
      hH.toFinset.card * B.card ≤ c * (projectionFactor r * (f.box f.l).card) ∧
      (∀ a ∈ H, ∀ b ∈ H, ∀ y ∈ B, ∀ z ∈ B, a + ψ y = b + ψ z → a = b ∧ y = z) ∧
      ∀ b ∈ f.H, ∀ z : Grid r, ‖project (coords f) V z‖ ≤ Real.sqrt r →
        ∃ a ∈ H, ∃ y ∈ B, b + f.φ z = a + ψ y := by
  obtain ⟨W,n,B,P,hs,_,hi,hB,he,hc,hsize,_,_,_⟩ := project_frame f hf
  obtain ⟨d, hd, ⟨e⟩⟩ := projected_grid (hs.generated hf.generated)
  let q := project (coords f) W
  let p := q.rangeRestrict
  have hp : Function.Surjective p := q.rangeRestrict_surjective
  have hi' : (f.H.comap f.φ).relIndex p.ker ≠ 0 := by
    unfold p
    rw [AddMonoidHom.ker_rangeRestrict]
    exact hi
  let H := enlarged f.H f.φ p
  have hH : H.carrier.Finite := enlarged_finite f.H f.φ p f.hf hi'
  obtain ⟨s,h⟩ := Module.projective_lifting_property p.toIntLinearMap e.toAddMonoidHom.toIntLinearMap hp
  have hπ (z : Grid d) : p (s z) = e z := LinearMap.congr_fun h z
  let B' := B.image e.symm
  have hb (z : Grid d) : z ∈ B' ↔ e z ∈ B := by
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rwa [e.apply_symm_apply]
    · intro hz
      exact mem_image.mpr ⟨e z, hz, e.symm_apply_apply _⟩
  refine ⟨d,B',q.range.subtype.comp e.toAddMonoidHom,H,hH,f.φ.comp s.toAddMonoidHom,
    ?_,fun y => (hb y).trans (hB _),?_,?_,?_⟩
  · exact (Nat.add_le_add_left (Submodule.finrank_mono hs.dimension.1) _).trans hd
  · have hcard : hH.toFinset.card = Nat.card H := by
      change _ = Nat.card H.carrier
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset hH.toFinset, hH.coe_toFinset]
    unfold B'
    rw [hcard, card_image_of_injective _ e.symm.injective]
    unfold H p
    rw [enlarged_card, AddMonoidHom.ker_rangeRestrict]
    exact hc.ge.trans hsize
  · intro a ha b hb' y hy z hz hxy
    have h' := projected_injective f.H f.φ p he (x := s y) (y := s z)
      (by rw [hπ]; exact (hb y).mp hy) (by rw [hπ]; exact (hb z).mp hz) ha hb' hxy
    rw [hπ, hπ] at h'
    have := e.injective h'
    subst z
    exact ⟨add_right_cancel hxy, rfl⟩
  · intro b hb' z hz
    have hy : e.symm (p z) ∈ B' := mem_image_of_mem _
      ((hB _).mpr ((project_mono hs.dimension.1 z).trans hz))
    have h' : p z = p (s (e.symm (p z))) := by rw [hπ, e.apply_symm_apply]
    obtain ⟨a, ha, heq⟩ := change_lift f.H f.φ p h' hb'
    exact ⟨a, ha, _, hy, heq⟩

end Bukh.Rank.Projection
