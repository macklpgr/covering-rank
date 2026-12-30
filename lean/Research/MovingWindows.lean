import Research.AxisCost
import Research.AxisPrefix
import Research.MeshOutput
import Research.MeshScale
import Research.RelationPrefix
import Research.WindowBudget

/-! Construction of moving windows at every proper intermediate cover.
The same finite family and the same measure are used for both lists. -/
noncomputable section
namespace Bukh.Rank
open Finset Real Module Prefix Moving Bukh.Rank.Dual
open scoped Classical

variable {G : Type} [AddCommGroup G] {r s : ℕ} {A T : Finset G} {K ε : ℝ} {h : ℕ}

private lemma same_coset (F : Frame G r) {g : Mesh.Coset F → G}
    (hg : ∀ c, QuotientAddGroup.mk (g c) = c) (c d : Mesh.Coset F)
    (p q : Grid r × F.H) (he : g c + psi F p = g d + psi F q) : c = d := by
  let φ := QuotientAddGroup.mk' (psi F).range
  have hg' (a) : φ (g a) = a := hg a
  have hz (a) : φ (psi F a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  simpa only [map_add,hg',hz,add_zero] using congrArg φ he

private lemma complement_index (F : Frame G r) (x : Basis (Fin s) ℝ (relSpace F)) :
    s + finrank ℝ (relSpace F)ᗮ = r := by
  have h := (relSpace F).finrank_add_finrank_orthogonal
  simpa only [finrank_eq_card_basis x, finrank_euclideanSpace,Fintype.card_fin] using h

/-- A proper box with the required cost and dimension admits a complete
family of incidence and prefix witnesses. Small doubling itself is needed
only when converting this family into reductions. -/
theorem cell_estimates (F : Frame G r) (ha : A.Nonempty)
    (hc : Covers A T (F.box F.l)) (hk : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hh : (h:ℝ) ≤ kappa K) (hr : 1 ≤ r) (hr' : (r:ℝ) ≤ 10^33 * kappa K)
    (hcap : Cost A T (F.box F.l) ≤ cap (10^66 * scaleR K ε) (rate (10^66) (factor K h))) :
    CellEstimates A T (F.box F.l) r K ε (10^66 * scaleR K ε) := by
  let : Fintype F.H := F.hf.fintype
  obtain ⟨S,hs⟩ := exists_pieces ha F hc hε
  obtain ⟨s,x,β,hsr,hx,hgap,hβ,hbij,hd,hw,hw'⟩ := frame_basis F hr
  let d := finrank ℝ (relSpace F)ᗮ
  have hdim : s+d = r := complement_index F x
  let u := stdOrthonormalBasis ℝ (relSpace F)ᗮ
  let ι : Fin s ⊕ Fin d ≃ Fin r := finSumFinEquiv.trans (finCongr hdim)
  have hΔ := slotSize_pos F β ι hr
  obtain ⟨m,e,L,hm,he,hgrid,he',hL,hL₀,hL₁,hscale⟩ := mesh_scale _ hr hε hΔ
  obtain ⟨hsur,hint,hfaith⟩ := mesh_kernel F β u ι m hm hβ hbij
  have hper := slot_period F β ι hL₁
  have hlist : ∀ i, i ∈ List.ofFn (arc ι) ↔ i ∈ circles ι := by
    intro i
    simp [arc,circles]
  obtain ⟨U,g,B,_,hg,hperiod,hne,hB,hin,hout⟩ :=
    Mesh.cell_masses F β (circles ι) (List.ofFn (arc ι)) L (meshCoord F β u ι m)
      ha hr hε hε' hβ hbij hlist (List.nodup_ofFn.mpr (arc_injective ι)) hm he'
      hL hper hscale hsur hint (slot_width F β ι u hm hL₁)
      (sub_union hs (M:=T) Subset.rfl) hs.mass
  let W i := 2*(m:ℝ)*spanSize F β ι i
  have H : Layout (psi F) (meshCoord F β u ι m) g (circles ι) m L W U S T B := by
    refine ⟨same_coset F hg,hint,hfaith,hL,hper,?_,hperiod,fun a h p hp => (hB a h p hp).2,
      slot_diam F β ι u hL₁ hs,?_,hne⟩
    · exact fun i => (hL₁ i).trans
        (mul_le_mul_of_nonneg_left (slotSize_le F β ι i) (by positivity))
    · intro a ha' p hp
      obtain ⟨t,ht,hp'⟩ := mem_biUnion.mp (hB a ha' p hp).1
      obtain ⟨b,hb,heq⟩ := mem_image.mp hp'
      exact ⟨t,ht,b,hb,heq.symm⟩
  let N := ⌈(256 * ((r:ℝ)+1)^4)^r⌉₊
  have hN : (∏ i, 2 * (W i / L i)) ≤ (N:ℝ) :=
    (full_bound hm hsr (by omega : d ≤ r) hΔ (spanSize_nonneg F β ι) hL₀
      (spanSize_prod F β ι hw')).trans (Nat.le_ceil _)
  obtain ⟨hN₀,hlog⟩ := lift_count_cost hk hε hε' hr'
  let μ := fun _ : Mesh.Coset F × Grid r => (∏ i, (L i:ℝ))⁻¹
  have hμ : ∀ a ∈ U, 0 ≤ μ a := fun _ _ => by unfold μ; positivity
  have hc' := axis_cost ha hc hk hε hε' hh hr' hcap hN₀ hlog
  obtain ⟨axes,haxes,hfirst⟩ := axis_prefixes ha hc hε hs (active (psi F) g S B)
    hμ (fun _ hu _ hp => H.cover hu hp) (by
      rintro a _ t _ ⟨l,hl⟩
      obtain ⟨_,b,hb,_⟩ := mem_active.mp hl
      exact ⟨b,hb⟩)
    (fun _ hu _ ht => Nat.cast_le.mp ((H.local_bound hu ht).trans hN))
    (fun _ ht => H.weighted hN ht) hc'
  obtain ⟨J,hJ,hout',hf⟩ := hout axes
  obtain ⟨b,hb,hsecond⟩ := relation_prefixes ha hs hk hε hε' hr hr' hdim.le x β u ι
    hx hgap hβ hd hw hm he hgrid H J hJ hf
  obtain ⟨hδ,hbudget⟩ := window_budget hk hε hε' hr'
  exact ⟨F,inferInstance,_,U,μ,fun a => g a.1,B,axes,b,J.card,10^64 * scaleR K ε,
    haxes,hμ,hδ,hbudget,hb,rfl,hin,hout',hfirst,hsecond⟩

theorem moving_windows : MovingWindows (10^66) (10^32) := by
  intro G inst A ha K ε hk _ hε hε' h hh
  dsimp only
  intro T P r hc hp he he' hcap
  obtain ⟨F,rfl⟩ := frame_of_box hp
  obtain ⟨hr,hr'⟩ := visited_rank hk hε hε' he he'
  exact cell_estimates F ha hc hk hε hε' hh hr hr' hcap

end Bukh.Rank
