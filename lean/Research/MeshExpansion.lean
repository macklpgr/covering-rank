import Research.HighPrefix

/-! Equal-mesh window positions. A pair of cosets may introduce an
arbitrary shift in the grid of output positions. Translation followed by
reduction modulo the angular periods preserves the number of cells. -/

noncomputable section
namespace Bukh.Rank.Angular
open Finset Compression Layers Real
open scoped Classical Pointwise

variable {C : Type} {r : ℕ}

lemma wrap_idem (I : Finset (Fin r)) (m : ℕ) (x : Grid r) :
    wrap I m (wrap I m x) = wrap I m x := by
  ext i
  by_cases hi : i ∈ I <;> simp [wrap,hi]

lemma wrap_add (I : Finset (Fin r)) (m : ℕ) (x y : Grid r) :
    wrap I m (wrap I m x + y) = wrap I m (x + y) := by
  ext i
  by_cases hi : i ∈ I <;> simp [wrap,hi]

lemma wrap_add_cancel (I : Finset (Fin r)) (m : ℕ) {x y t : Grid r}
    (h : wrap I m (x + t) = wrap I m (y + t)) : wrap I m x = wrap I m y := by
  have h' := congrArg (fun z => wrap I m (z + -t)) h
  simpa only [wrap_add,add_neg_cancel_right] using h'

/-- A cell meeting a shifted sum. Each coordinate may carry one unit. -/
def meshHit [AddCommGroup C] (I : Finset (Fin r)) (m : ℕ) (shift : C → C → Grid r)
    (a b y : C × Grid r) : Prop :=
  y.1 = a.1 + b.1 ∧ ∃ z ∈ cube r 2, y.2 = wrap I m (a.2 + b.2 + z + shift a.1 b.1)

variable {U V : Finset (C × Grid r)} {I J : Finset (Fin r)} {m e : ℕ}
  {W : C × Grid r → ℕ} {shift : C → C → Grid r} {a b : C} {k : ℕ}

private lemma layer_mem {x : C × Grid r} (hx : x ∈ layer U Prod.fst W a k) :
    x ∈ U ∧ x.1 = a := by
  obtain ⟨hu,ha⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp hu).1,ha⟩

private lemma layer_support :
    (layer U Prod.fst W a k).image Prod.snd ⊆ support U a := by
  apply image_subset_iff.mpr
  intro x hx
  exact mem_image_of_mem Prod.snd (mem_filter.mpr (layer_mem hx))

private lemma layer_count :
    ((layer U Prod.fst W a k).image Prod.snd).card = (layer U Prod.fst W a k).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((layer_mem hx).2.trans (layer_mem hy).2.symm) he

variable [AddCommGroup C]

/-- Shifting the wrapped sum into the output coset gives an injection into
the output layer. The proof only uses the output cells forced by the hits. -/
private lemma shifted_count
    (hv : ∀ x ∈ U, ∀ y ∈ U, ∀ u, meshHit I m shift x y u → u ∈ V) :
    (circleSum I m ((layer U Prod.fst W a k).image Prod.snd)
        ((layer U Prod.fst W b k).image Prod.snd)).card ≤
      (sumCells V (meshHit I m shift) (layer U Prod.fst W a k)
        (layer U Prod.fst W b k)).card := by
  let f (z : Grid r) := (a+b,wrap I m (z + shift a b))
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,u,hu,rfl⟩ := mem_add.mp ht
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨hx',ha⟩ := layer_mem hx
    obtain ⟨hy',hb⟩ := layer_mem hy
    have hit : meshHit I m shift x y (f (wrap I m (x.2 + y.2 + u))) :=
      ⟨by simp only [f,ha,hb],u,hu,by simp only [f,ha,hb,wrap_add]⟩
    exact mem_filter.mpr ⟨hv x hx' y hy' _ hit,x,hx,y,hy,hit⟩
  · intro x hx y hy h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    have he := wrap_add_cancel I m (x := wrap I m p) (y := wrap I m q)
      (t := shift a b) (congrArg Prod.snd h)
    simpa only [wrap_idem] using he

/-- The same marks work for every layer and every prefix. The input
support must list exactly the positions to which we wish to attach the
prefix witnesses. Its nonemptiness allows a witness even for no marks. -/
theorem mesh_expansion (U V : Finset (C × Grid r)) (D : Finset C)
    (W : C × Grid r → ℕ) (shift : C → C → Grid r)
    {axes : List (Fin r)} {I : Finset (Fin r)} {m e : ℕ} {w η τ : ℝ}
    (hu : U.Nonempty) (ha : ∀ i, i ∈ axes ↔ i ∈ I) (hn : axes.Nodup)
    (hm : 0 < m) (he : (e:ℝ) ≤ 2*m*η) (hη : η ≤ 1/4) (hw : 0 ≤ w)
    (hp : InPeriod I m (U.image Prod.snd))
    (hv : ∀ a ∈ U, ∀ b ∈ U, ∀ y, meshHit I m shift a b y → y ∈ V) :
    ∃ J ⊆ I, PairExpansion D U V (fun _ => w) (fun _ => w * exp (-τ))
        Prod.fst (meshHit I m shift) W ((2:ℝ)^(r-J.card) * exp (-(4*I.card*η+τ))) ∧
      ∀ first last : List (Fin r), first ++ last = axes →
        ∃ (c : C) (z : Grid r) (E : Finset (Grid r)), E.Nonempty ∧
          (∀ x ∈ E, (c,x) ∈ U ∧ ∀ i ∉ first, x i = z i) ∧
          e ^ (J ∩ first.toFinset).card ≤ (E.image (project (J ∩ first.toFinset))).card := by
  obtain ⟨J,hJ,hmax,c,hpref⟩ := high_prefix hu axes hn I e
  refine ⟨J,hJ,?_,fun first last h => ⟨c,hpref first last h⟩⟩
  intro k a _ b _
  let P := fun d : C => (layer U Prod.fst W d k).image Prod.snd
  have hper (d : C) : InPeriod I m (P d) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hp _ (mem_image_of_mem Prod.snd (layer_mem hx).1)
  have hh (d : C) : ∀ z ∈ run axes (P d), (high I e z).card ≤ J.card :=
    fun _ hz => hmax d _ (run_mono axes layer_support hz)
  have h := angular_torus ha hm he hη (card_le_card hJ) (hper a) (hper b) (hh a) (hh b)
  have h' := h.trans (Nat.cast_le.mpr (shifted_count hv))
  dsimp only [P] at h'
  rw [layer_count,layer_count] at h'
  dsimp only
  simp only [mass,sum_const,nsmul_eq_mul,← min_mul_of_nonneg _ _ hw]
  rw [neg_add,exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h' (mul_nonneg hw (exp_pos (-τ)).le))
  ring

end Bukh.Rank.Angular
