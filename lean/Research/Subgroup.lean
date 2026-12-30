import Research.Rank

/-! Size normalization inside a finite subgroup. A subgroup of maximal size
below the cutoff has no short return along any direction outside it. This
avoids choosing a composition series. -/

noncomputable section
namespace Bukh.Rank

open Finset
variable {G : Type} [AddCommGroup G]

/-- A nonzero return after `k` steps bounds the number of cosets visited. -/
private lemma return_bound (S : AddSubgroup G) (sf : S.carrier.Finite) (x : G)
    (tf : (S ⊔ AddSubgroup.zmultiples x).carrier.Finite) (k : ℤ)
    (hk : k ≠ 0) (hr : k • x ∈ S) : tf.toFinset.card ≤ k.natAbs * sf.toFinset.card := by
  classical
  let I := Ico (0 : ℤ) k.natAbs
  let f := fun p : ℤ × G => p.2 + p.1 • x
  have hs : tf.toFinset ⊆ (I ×ˢ sf.toFinset).image f := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp (tf.mem_toFinset.mp hz)
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    refine mem_image.mpr ⟨(a % k, y + (a / k) • (k • x)), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_Ico.mpr ⟨Int.emod_nonneg _ hk, Int.emod_lt _ hk⟩
    · exact sf.mem_toFinset.mpr (S.add_mem hy (S.zsmul_mem hr _))
    · change y + (a / k) • k • x + (a % k) • x = y + a • x
      rw [add_assoc, ← mul_smul, mul_comm (a / k), add_comm (_ • x), ← add_smul,
        Int.emod_add_mul_ediv]
  have hc : I.card = k.natAbs := by simp only [I, Int.card_Ico, sub_zero, Int.toNat_natCast]
  exact (card_le_card hs).trans (card_image_le.trans_eq (by rw [card_product, hc]))

/-- Choose the smaller subgroup and a direction whose first nontrivial
return would violate its maximality if it cost at most `n` points. -/
private lemma long_direction (H : AddSubgroup G) (hf : H.carrier.Finite)
    (n : ℕ) (hn : 0 < n) (hlt : n < hf.toFinset.card) :
    ∃ (S : AddSubgroup G) (sf : S.carrier.Finite) (x : G), S ≤ H ∧ x ∈ H ∧
      sf.toFinset.card ≤ n ∧
      ∀ k : ℤ, k.natAbs * sf.toFinset.card ≤ n → k • x ∈ S → k = 0 := by
  classical
  let P := fun t : ℕ => ∃ (S : AddSubgroup G) (sf : S.carrier.Finite),
    S ≤ H ∧ sf.toFinset.card = t
  have h1 : P 1 := by
    have f : (⊥ : AddSubgroup G).carrier.Finite := by
      change (↑(⊥ : AddSubgroup G) : Set G).Finite
      rw [AddSubgroup.coe_bot]
      exact Set.finite_singleton _
    refine ⟨⊥, f, bot_le, ?_⟩
    have e : f.toFinset = {0} := by ext; simp
    rw [e, card_singleton]
  obtain ⟨S, sf, hs, e⟩ := Nat.findGreatest_spec (show 1 ≤ n from hn) h1
  have hsle : sf.toFinset.card ≤ n := e.le.trans (Nat.findGreatest_le _)
  obtain ⟨x, hx, hx'⟩ := not_subset.mp
    (show ¬ hf.toFinset ⊆ sf.toFinset from fun h => (not_le.mpr hlt) ((card_le_card h).trans hsle))
  have hxH : x ∈ H := hf.mem_toFinset.mp hx
  refine ⟨S, sf, x, hs, hxH, hsle, ?_⟩
  intro k hk hr
  by_contra hk'
  let T := S ⊔ AddSubgroup.zmultiples x
  have ht : T ≤ H := sup_le hs (AddSubgroup.zmultiples_le.mpr hxH)
  have tf : T.carrier.Finite := hf.subset ht
  have hmore : sf.toFinset ⊂ tf.toFinset := by
    refine (ssubset_iff_of_subset (Set.Finite.toFinset_mono (show S ≤ T from le_sup_left))).mpr
      ⟨x, tf.mem_toFinset.mpr ?_, hx'⟩
    exact (show AddSubgroup.zmultiples x ≤ T from le_sup_right) (AddSubgroup.mem_zmultiples x)
  exact Nat.findGreatest_is_greatest (e.symm.trans_lt (card_lt_card hmore))
    ((return_bound S sf x tf k hk' hr).trans hk) ⟨T, tf, ht, rfl⟩

private lemma radius_bounds {t n m : ℕ} (ht : 0 < t) (htn : t ≤ n) (hm : 1 ≤ m) :
    let l := n / (4 * m * t)
    (2*l + 1)*t ≤ n ∧ n ≤ 4*m*((2*l + 1)*t) ∧ 2*(m*l)*t ≤ n := by
  intro l
  have hlo : 4*m*t*l ≤ n := Nat.mul_div_le _ _
  have hhi : n < 4*m*t*(l+1) := Nat.lt_mul_div_succ _ (by positivity)
  refine ⟨?_, hhi.le.trans ?_, ?_⟩
  · by_cases h : l = 0
    · simpa [h] using htn
    · have : 2*l + 1 ≤ 4*m*l := by
        have := Nat.mul_le_mul_right l hm
        rw [mul_assoc]
        omega
      exact (Nat.mul_le_mul_right t this).trans (by rw [mul_right_comm]; exact hlo)
  · rw [mul_assoc (4*m), mul_comm t (l+1)]
    gcongr
    omega
  · nlinarith only [hlo, Nat.zero_le (m*t*l)]

/-- The zero-radius case must have rank zero, since `ProperBox` requires
strictly positive side lengths. -/
private lemma zero_radius (S : AddSubgroup G) (sf : S.carrier.Finite) (m : ℕ) :
    ProperBox sf.toFinset 0 m := by
  refine ⟨S, sf, Fin.elim0, 0, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro a
    constructor
    · exact fun h => ⟨a, sf.mem_toFinset.mp h, 0, fun i => Fin.elim0 i, by simp⟩
    · rintro ⟨y, hy, z, _, rfl⟩
      simpa using hy
  · intro y _ y' _ z z' _ _ he
    exact ⟨by simpa using he, Subsingleton.elim _ _⟩

/-- Inside an oversized subgroup, construct an `m`-proper box of rank at
most one, with cardinality between `n/(4m)` and `n`. -/
theorem subgroup_box (H : AddSubgroup G) (hf : H.carrier.Finite) (n m : ℕ)
    (hn : 0 < n) (hm : 1 ≤ m) (hlt : n < hf.toFinset.card) :
    ∃ (Q : Finset G) (d : ℕ), ProperBox Q d m ∧ d ≤ 1 ∧ Q.card ≤ n ∧
      n ≤ 4 * m * Q.card ∧ ∀ x ∈ Q, x ∈ H := by
  classical
  obtain ⟨S, sf, x, hs, hx, hsle, hret⟩ := long_direction H hf n hn hlt
  have hpos : 0 < sf.toFinset.card := card_pos.mpr ⟨0, sf.mem_toFinset.mpr S.zero_mem⟩
  let l := n / (4 * m * sf.toFinset.card)
  obtain ⟨hupper, hlower, hshort⟩ := radius_bounds hpos hsle hm
  by_cases hl : l = 0
  · refine ⟨sf.toFinset, 0, zero_radius S sf m, Nat.zero_le _, hsle, ?_, ?_⟩
    · simpa [show n / (4*m*sf.toFinset.card) = 0 from hl] using hlower
    · exact fun y hy => hs (sf.mem_toFinset.mp hy)
  have hinj : ∀ y ∈ S, ∀ y' ∈ S, ∀ a b : ℤ, a.natAbs ≤ m*l → b.natAbs ≤ m*l →
      y + a • x = y' + b • x → y = y' ∧ a = b := by
    intro y hy y' hy' a b ha hb he
    have hdiff : (a-b).natAbs ≤ 2 * (m*l) := (Int.natAbs_sub_le a b).trans (by omega)
    have hmem : (a-b) • x ∈ S := by
      rw [sub_smul, show a • x - b • x = y' - y from
        sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans he)]
      exact S.sub_mem hy' hy
    have hab := sub_eq_zero.mp (hret (a-b) ((Nat.mul_le_mul_right _ hdiff).trans hshort) hmem)
    exact ⟨add_right_cancel (hab ▸ he : y + b • x = y' + b • x), hab⟩
  let I := Icc (-(l:ℤ)) (l:ℤ)
  have hI (a : ℤ) : a ∈ I ↔ a.natAbs ≤ l := by rw [mem_Icc]; omega
  have hmI (a : ℤ) (ha : a ∈ I) : a.natAbs ≤ m*l :=
    (hI a |>.mp ha).trans (Nat.le_mul_of_pos_left _ hm)
  let f := fun p : ℤ × G => p.2 + p.1 • x
  let Q := (I ×ˢ sf.toFinset).image f
  have hcard : Q.card = (2*l + 1)*sf.toFinset.card := by
    have hc : I.card = 2*l + 1 := by rw [Int.card_Icc]; omega
    unfold Q
    rw [card_image_of_injOn, card_product, hc]
    intro p hp p' hp' he
    obtain ⟨ha, hy⟩ := mem_product.mp hp
    obtain ⟨hb, hy'⟩ := mem_product.mp hp'
    obtain ⟨he₁, he₂⟩ := hinj _ (sf.mem_toFinset.mp hy) _ (sf.mem_toFinset.mp hy')
      _ _ (hmI _ ha) (hmI _ hb) he
    exact Prod.ext he₂ he₁
  refine ⟨Q, 1, ?_, le_rfl, hcard.le.trans hupper, ?_, ?_⟩
  · let φ : Grid 1 →+ G := AddMonoidHom.mk' (fun z => z 0 • x)
      (fun _ _ => by simp only [Pi.add_apply, add_smul])
    refine ⟨S, sf, fun _ => l, φ, fun _ => Nat.pos_of_ne_zero hl, ?_, ?_⟩
    · intro u
      constructor
      · intro hu
        obtain ⟨⟨a,y⟩, hp, rfl⟩ := mem_image.mp hu
        obtain ⟨ha, hy⟩ := mem_product.mp hp
        exact ⟨y, sf.mem_toFinset.mp hy, fun _ => a, fun _ => (hI _).mp ha, rfl⟩
      · rintro ⟨y, hy, z, hz, rfl⟩
        exact mem_image.mpr ⟨(z 0, y), mem_product.mpr ⟨(hI _).mpr (hz 0),
          sf.mem_toFinset.mpr hy⟩, rfl⟩
    · intro y hy y' hy' z z' hz hz' he
      obtain ⟨hyy, hzz⟩ := hinj _ hy _ hy' (z 0) (z' 0) (hz 0) (hz' 0) he
      exact ⟨hyy, funext fun i => by rw [Fin.eq_zero i]; exact hzz⟩
  · rw [hcard]; exact hlower
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact H.add_mem (hs (sf.mem_toFinset.mp (mem_product.mp hp).2)) (H.zsmul_mem hx _)

end Bukh.Rank
