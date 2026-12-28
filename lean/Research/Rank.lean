import Research.Iteration

/-! The rank theorem as a precise conditional statement. The assumptions
are the starting cover, two ordered geometric estimates and normalization. -/
noncomputable section
namespace Bukh.Rank
open Real Prefix
variable {G : Type} [AddCommGroup G]

/-- The set P is exactly the image of the box. Properness is imposed
on m times the original parameter box, including subgroup entries. -/
def ProperBox (P : Finset G) (r m : ℕ) : Prop :=
  ∃ (H : AddSubgroup G) (_ : H.carrier.Finite) (l : Fin r → ℕ) (φ : Grid r →+ G),
    (∀ i, 0 < l i) ∧
    (∀ x, x ∈ P ↔ ∃ y ∈ H, ∃ z : Grid r, (∀ i, (z i).natAbs ≤ l i) ∧ x = y + φ z) ∧
    ∀ y ∈ H, ∀ y' ∈ H, ∀ z z' : Grid r, (∀ i, (z i).natAbs ≤ m * l i) →
      (∀ i, (z' i).natAbs ≤ m * l i) → y + φ z = y' + φ z' → y = y' ∧ z = z'

def Cost (A T P : Finset G) : ℝ :=
  log ((T.card:ℝ) * P.card / A.card) + log T.card

def State (A : Finset G) (j e : ℕ) (V : ℝ) : Prop :=
  ∃ (T P : Finset G) (r : ℕ), Covers A T P ∧ ProperBox P r 1 ∧
    r - j = e ∧ Cost A T P ≤ V

def Goal (A : Finset G) (b m : ℕ) (V : ℝ) : Prop :=
  ∃ (T P : Finset G) (r : ℕ), Covers A T P ∧ ProperBox P r m ∧
    r ≤ b ∧ P.card ≤ A.card ∧ (T.card:ℝ) ≤ (3*(m:ℝ))^b * exp V

def kappa (K : ℝ) := log K / log 2
def target (K ε : ℝ) := ⌊kappa K + ε⌋₊
def scaleR (K ε : ℝ) := kappa K * log ((2+kappa K)/ε)
def factor (K : ℝ) (h : ℕ) := 1 + log ((2+kappa K)/(1+h))
def rate (C B : ℝ) := (16*C*B)⁻¹

/-- The full quantifiers of the box-cover conclusion. -/
def RankBound : Prop := ∃ D : ℝ, 0 < D ∧
  ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
  ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 →
  ∀ h m : ℕ, (h:ℝ) ≤ kappa K → 1 ≤ m →
  Goal A (target K ε + h) m (D * scaleR K ε * (factor K h)^2)

/-- The geometrical content needed for the iteration. R is a bound on
the additive cost in one step whenever the current V is below cap R a. -/
def Inputs (C : ℝ) : Prop := ∃ D : ℝ, 2 ≤ D ∧
  ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
  ∀ K ε : ℝ, 2 ≤ K → doubling A ≤ K → 0 < ε → ε ≤ 1 →
  ∀ h m : ℕ, (h:ℝ) ≤ kappa K → 1 ≤ m →
  let j := target K ε
  let R := C * scaleR K ε
  let a := rate C (factor K h)
  let valid := fun (e : ℕ) (V : ℝ) => (e:ℝ) ≤ D * kappa K ∧ State A j e V
  (∃ e : ℕ, valid e R ∧ log e - log (h+1:ℝ) ≤ C * factor K h) ∧
  (∀ e V, h < e → V ≤ cap R a → valid e V → Savings valid R e V) ∧
  (∀ e V, e ≤ h → valid e V → Goal A (j+h) m (V+R))

lemma goal_mono {A : Finset G} {b m : ℕ} {U V : ℝ} (h : Goal A b m U)
    (hle : U ≤ V) : Goal A b m V := by
  obtain ⟨T,P,r,h1,h2,h3,h4,h5⟩ := h
  exact ⟨T,P,r,h1,h2,h3,h4,h5.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr hle) (by positivity))⟩

def constant (C : ℝ) := (9*((1+64*C^2)*exp 1+1)+1)*C

lemma budget {C X B : ℝ} (hc : 1 ≤ C) (hx : 0 ≤ X) (hb : 1 ≤ B) :
    9*(cap (C*X) (rate C B)+C*X) + C*X ≤ constant C * X * B^2 := by
  have hc' : 0 < C := by linarith
  have hb' : 0 < B := by linarith
  have h1 : 0 ≤ (9*exp 1+10) * C*X * (B^2-1) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h2 : cap (C*X) (rate C B) = (C*X + 64*C^3*X*B^2)*exp 1 := by
    unfold cap rate
    field_simp
    ring
  rw [h2,constant]
  linarith only [h1]

theorem rank_of_inputs {C : ℝ} (hc : 1 ≤ C) (geom : Inputs C) : RankBound := by
  have hc' : 0 < C := by linarith
  refine ⟨constant C,by unfold constant; positivity,?_⟩
  intro G inst A ha K ε hk hK hε hε' h m hh hm
  have hk1 : 1 ≤ kappa K := by
    unfold kappa
    rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),one_mul]
    exact log_le_log (by norm_num) hk
  have hx : 0 ≤ scaleR K ε := mul_nonneg (by linarith)
    (log_nonneg ((le_div_iff₀ hε).mpr (by linarith)))
  have hb : 1 ≤ factor K h := le_add_of_nonneg_right
    (log_nonneg ((le_div_iff₀ (by positivity : (0:ℝ) < 1+h)).mpr (by linarith)))
  have hb' : 0 < factor K h := by linarith
  have hr : 0 ≤ C * scaleR K ε := mul_nonneg hc'.le hx
  have hp : 0 < rate C (factor K h) := by unfold rate; positivity
  have hp' : rate C (factor K h) ≤ 1/2 := by
    unfold rate
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨_,_,geom⟩ := geom
  obtain ⟨⟨e,hs,he⟩,moves,norm⟩ := geom G A ha K ε hk hK hε hε' h m hh hm
  have horiz : 16*rate C (factor K h)*(log e - log (h+1:ℝ)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*rate C (factor K h))).trans_eq ?_
    unfold rate
    field_simp
  obtain ⟨e',V,hle,hV,hstep⟩ := finish hr hp hp' hs horiz moves
  exact goal_mono (norm e' V hle hstep)
    ((add_le_add_left hV _).trans (budget hc hx hb))

end Bukh.Rank
