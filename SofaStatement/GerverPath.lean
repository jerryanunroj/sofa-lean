import SofaStatement.GerverContact
import SofaStatement.GerverWidth

/-!
# Identification of the entire Gerver path

All four parameters are explicit. In particular the path theorem does not assume
the existence or uniqueness of a solution, or any optimality result.
-/

noncomputable section
namespace AngledSofa.Bridge
open Real Set GerverFormula
local notation "L" => (Real.pi / 2)

variable {φ ψ lam : ℝ}
local notation "F" => fivePhaseArm L φ ψ lam
local notation "A₀" => (fI L lam φ - 1)
local notation "B₀" => (gI L lam φ - 1)
local notation "X" => x A₀ B₀ φ ψ
local notation "Y" => y A₀ B₀ φ ψ

/-- The two end cases in Gerver's formula are the constant parts of the contact curve. -/
theorem gerver_path_coordinates {A B : ℝ} (hp : φ ≤ ψ) (hq : ψ ≤ L / 2) (t : ℝ) :
    p A B φ ψ t =
      !₂[x A B φ ψ (L - t) * cos t + y A B φ ψ (L - t) * sin t - 1,
        y A B φ ψ t * cos t - (4 * x A B φ ψ 0 - 2 - x A B φ ψ t) * sin t - 1] := by
  have h₁ : (if t ≤ φ then cos t - 1
      else x A B φ ψ (L - t) * cos t + y A B φ ψ (L - t) * sin t - 1) =
      x A B φ ψ (L - t) * cos t + y A B φ ψ (L - t) * sin t - 1 := by
    split_ifs with ht
    · obtain ⟨hx, hy⟩ := contact_tail (A := A) (B := B) hp hq (show L - φ ≤ L - t by linarith)
      simp [hx, hy]
    · rfl
  have h₂ : (if t ≤ L - φ then
        y A B φ ψ t * cos t - (4 * x A B φ ψ 0 - 2 - x A B φ ψ t) * sin t - 1
      else -(4 * x A B φ ψ 0 - 3) * sin t - 1) =
      y A B φ ψ t * cos t - (4 * x A B φ ψ 0 - 2 - x A B φ ψ t) * sin t - 1 := by
    split_ifs with ht
    · rfl
    · obtain ⟨hx, hy⟩ := contact_tail (A := A) (B := B) hp hq (not_le.mp ht).le
      rw [hx, hy]
      ring
  rw [p, h₁, h₂]

/-- The reflection axis has abscissa 2 x(0) − 1 in the chosen frame. -/
theorem gerver_axis (h : FivePhaseSpec L φ ψ lam) :
    1 + outerCorner L F L 0 = 4 * X 0 - 2 := by
  have e := (gerver_contact h 0 (by positivity)).1
  have h₁ := h.1
  have hp := h.2.1
  have hq := h.2.2.1
  have hend : F L = lam := by
    rw [fivePhaseArm_of_gt (by linarith) (by linarith) (by linarith), sub_self, gI_zero]
    simp
  rw [contactX, sub_zero, hend, cos_zero] at e
  linarith [gerver_width h]

/-- Identity of the two explicit paths at every angle of the turn, including all cuts. -/
theorem pathOfArm_eq_gerverFormula (h : FivePhaseSpec L φ ψ lam) (t : ℝ)
    (ht : t ∈ Icc 0 L) : pathOfArm L F t = p A₀ B₀ φ ψ t := by
  obtain ⟨hx, hy⟩ := gerver_contact h t ht.2
  obtain ⟨hx', hy'⟩ := gerver_contact h (L - t) (sub_le_self _ ht.1)
  obtain ⟨hsx, hsy⟩ := corner_reflection h.continuous_arm t
  have axis := gerver_axis h
  have hpair : outerCorner L F t = !₂[outerCorner L F t 0, outerCorner L F t 1] := by
    ext i
    fin_cases i <;> rfl
  have hrot : pathOfArm L F t =
      !₂[outerCorner L F t 0 * cos t + outerCorner L F t 1 * sin t - 1,
        outerCorner L F t 1 * cos t - outerCorner L F t 0 * sin t - 1] := by
    rw [pathOfArm, hpair, rotation_apply_coord, tan_pi_div_two_div_two]
    ext i
    fin_cases i <;> simp
    ring
  rw [hrot, gerver_path_coordinates h.2.1.le h.2.2.1.le, ← hx', ← hy', ← hx, ← hy]
  simp only [contactX, contactY, sub_sub_cancel, sin_pi_div_two_sub, cos_pi_div_two_sub]
  have hxx : outerCorner L F (L - t) 0 = 4 * X 0 - 2 - outerCorner L F t 0 := by linarith
  rw [hxx, ← hsy]
  ext i
  fin_cases i <;> simp <;> ring

/-- Equality of the sets obtained from the paths. Only the restriction to [0, π/2] matters. -/
theorem fivePhaseSofa_eq_gerverFormula (h : FivePhaseSpec L φ ψ lam) :
    fivePhaseSofa L φ ψ lam = sofaOfRotateTranslatePath L (p A₀ B₀ φ ψ) := by
  have he := pathOfArm_eq_gerverFormula h
  have h₀ := he 0 ⟨le_rfl, by positivity⟩
  have h₁ := he L ⟨by positivity, le_rfl⟩
  simp only [fivePhaseSofa, sofaOfArm, sofaOfRotateTranslatePath, h₀, h₁]
  congr 1
  exact Set.iInter₂_congr fun t ht => by rw [he t ht]

/-- Selecting either set of parameters gives the same sofa once the respective
parameter claims are supplied. -/
theorem G_eq_gerverFormula (ha : AcuteParameters) (hg : ∃! c, tupleSpec c) :
    G L = GerverFormula.sofa := by
  have h := fivePhaseSpec_fivePhaseConstants ha (φStar_lt_pi_div_two ha) le_rfl
  let c := fivePhaseConstants L
  have hab : tupleSpec (fI L c.2.2 c.1 - 1, gI L c.2.2 c.1 - 1, c.1, c.2.1) :=
    abφθSpec_of_fivePhaseSpec h
  have he := hg.unique hab (show tupleSpec constants from Classical.epsilon_spec hg.exists)
  rw [G_of_lt (φStar_lt_pi_div_two ha), fivePhaseSofa_eq_gerverFormula h,
    GerverFormula.sofa, ← he]

end AngledSofa.Bridge
