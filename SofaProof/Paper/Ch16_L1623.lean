import SofaProof.Paper.Ch16_L1623Sign
import SofaProof.FiveSofa.L1623Loss

/-!
# Lemma 16.2.3 (Variation with the length)

**Lemma 16.2.3.** *Along `d = L` at fixed angle, `U_L > 0 > V_L`, `u_L > 0`, `v_L > 0` and
`Φ_L > -1/2`.*

`lemma_16_2_3` proves it for every `θ ∈ [π/2, θ₂]` and every `L ∈ (0, θ₂/2]` (the range of
Chapter 16), with the derivatives as genuine (two-sided) derivatives in `L`.

## Dictionary

The paper writes `a = -cos θ`, `s = sin θ`, `k = a/s`. On the diagonal `d = L` of the moment
problem of Section 16.1 (Lemma 16.1.1 with `d = L`):

| paper | Lean |
|---|---|
| `u(L)`, `v(L)` (solution of the moment equations at `d = L`) | `uDiag θ L = uSol a s L L`, `vDiag θ L = vSol a s L L` |
| `U = X(L)` (end of the upper arm) | `UDiag θ L = Xs a s L L L` |
| `V = Y(L)` (end of the lower arm) | `VDiag θ L = VSol a s L L` |
| `Φ(L)`, the root of (16.4) in `[0, π/2)` | `PhiDiag θ L = phiOf (Aph a s L L) (Bph a s L L)` |

`phiOf_spec` shows that `PhiDiag θ L` solves (16.4) in `[0, π/2)`, and `phase_unique` that this
root is unique, so `PhiDiag` is the paper's `Φ` along `d = L` (`PhiDiag_spec`).

## Proof

`lin_eqs` gives the two linearized moment equations (the two equations behind (16.15));
`ObtuseFive.lin_bounds` turns them into `g∗ > 0`, `u_L > 0` and `v_L > 0` (the bound
`u_L ≥ (1 - kL)(L/2 - 5L³/96) g∗/s` of (16.15)). Then

* `U_L = e^{-kL} u_L + (1 - aU)/s > 0`, since `aU < 1`;
* `V_L = g∗ - z(L) < 0` by the comparison argument of `comparison`, (16.16);
* `λ Φ_L = (s cos Φ + a sin Φ) u_L - sin Φ v_L ≥ -sin Φ v_L > -1 ≥ -λ/2`, from `λ ≥ 2`,
  `sin Φ ≤ (A - 1/2)/B < 0.28` and `v_L ≤ (1 + L/(2s)) g∗ < 2.45`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1623

open Real Set Filter Topology intervalIntegral AngledSofa.Paper.L1622

/-- `e^{kx} E(x) = ∫₀ˣ e^{2ky} dy` (Lean's `k = cos θ/sin θ`). -/
theorem expEw_eq (θ x : ℝ) :
    exp (cos θ / sin θ * x) * ObtuseFive.Ew θ x =
      ∫ y in (0 : ℝ)..x, exp (2 * (cos θ / sin θ) * y) := by
  rw [ObtuseFive.Ew_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← exp_add]
  congr 1
  ring

theorem expEw_mono (θ : ℝ) {x L : ℝ} (hxL : x ≤ L) :
    exp (cos θ / sin θ * x) * ObtuseFive.Ew θ x ≤ exp (cos θ / sin θ * L) * ObtuseFive.Ew θ L := by
  rw [expEw_eq, expEw_eq]
  have hi : ∀ b : ℝ, IntervalIntegrable (fun y => exp (2 * (cos θ / sin θ) * y)) MeasureTheory.volume 0 b :=
    fun b => by apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_interval_sub_left (hi L) (hi x)
  have h0 : 0 ≤ ∫ y in x..L, exp (2 * (cos θ / sin θ) * y) :=
    intervalIntegral.integral_nonneg hxL fun y _ => (exp_pos _).le
  linarith

theorem expEw_le {θ : ℝ} (hk : cos θ / sin θ ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    exp (cos θ / sin θ * x) * ObtuseFive.Ew θ x ≤ x := by
  rw [expEw_eq]
  have : ∫ y in (0 : ℝ)..x, exp (2 * (cos θ / sin θ) * y) ≤ ∫ y in (0 : ℝ)..x, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hx
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun y hy => ?_
    rw [exp_le_one_iff]
    nlinarith [hy.1]
  simpa using this

/-- `PhiDiag θ L` is the paper's `Φ`: the unique root of (16.4) in `[0, π/2)` along `d = L`. -/
theorem PhiDiag_spec {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) :
    PhiDiag θ L ∈ Ico 0 (π / 2) ∧
      Aph (-cos θ) (sin θ) L L * cos (PhiDiag θ L) -
          Bph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) = 1 / 2 ∧
      ∀ φ ∈ Ico 0 (π / 2), Aph (-cos θ) (sin θ) L L * cos φ -
          Bph (-cos θ) (sin θ) L L * sin φ = 1 / 2 → φ = PhiDiag θ L := by
  have hP := prm_at hθ hL0 hL
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hA := hP.Aph_gt hd
  have hB : 0 < Bph (-cos θ) (sin θ) L L := by linarith [hP.Bph_ge hd, hP.s_pos]
  have h := phiOf_spec hA.le hB
  refine ⟨h.1, h.2, fun φ hφ e => ?_⟩
  exact phase_unique (by linarith) hB ⟨hφ.1, hφ.2.le⟩ ⟨h.1.1, h.1.2.le⟩ e h.2

/-- The value `g∗ = g(L)` of the variation `g(x) = v_L e^{kx} - u_L E(x)/(2s)` of `Y(x)`
(paper's `k`; Lean's `-(cos θ/sin θ)`). -/
def gsD (θ L uL vL : ℝ) : ℝ := vL * exp (-(cos θ / sin θ) * L) - uL * ObtuseFive.Ew θ L / (2 * sin θ)

section Signs

variable {θ L uL vL : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
  (hu : HasDerivAt (uDiag θ) uL L) (hv : HasDerivAt (vDiag θ) vL L)
include hθ hL0 hL hu hv

/-- **`g∗ > 0`, `u_L > 0`, `u_L ≤ g∗` and `v_L > 0`** (from `lin_bounds`, (16.15)). -/
theorem lin_signs : 0 < gsD θ L uL vL ∧ 0 < uL ∧ uL ≤ gsD θ L uL vL ∧ 0 < vL := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, hk0, hk1, hs2⟩ := trig_Icc hθ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hLle := hP.L_le
  have hL1 : L ≤ 1 := hLle.trans (by norm_num)
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  obtain ⟨h1, h2⟩ := lin_eqs hθ hL0 hL hu hv
  have hM := hP.setup hd
  have hV1 : VDiag θ L < 1 := by
    have := hM.V_lt_one
    simp only [FiveSofa.Moments.pw, le_refl, if_true] at this
    rw [VDiag_eq hP]; exact this
  have hD : 0 < PivotNum.Dr L (sin θ) := by
    unfold PivotNum.Dr
    have hL2 : L ^ 2 ≤ 94 / 100 := by nlinarith
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hgs0, huL0, hr1, hr2, -, -, -⟩ := ObtuseFive.lin_bounds (k := cos θ / sin θ)
    (gs := gsD θ L uL vL) hs0 rfl (by linarith) hk1 hL0 hL1 hD (by linarith) h1 h2 rfl
  have huL : 0 < uL := by
    have hm : 0 < L / 2 - 5 * L ^ 3 / 96 := by
      have h5 : 5 * L ^ 2 < 48 := by nlinarith
      nlinarith [mul_pos hL0 (by linarith : (0 : ℝ) < 48 - 5 * L ^ 2)]
    have hkL : 0 < 1 + cos θ / sin θ * L := by nlinarith
    have : 0 < (1 + cos θ / sin θ * L) * (L / 2 - 5 * L ^ 3 / 96) / sin θ * gsD θ L uL vL := by
      positivity
    linarith
  have hr2' : uL ≤ gsD θ L uL vL := by
    have := FiveSofa.L1623.loss_r2B_le_one hL0.le hL1 hsg hs1
    nlinarith
  have hE0 := ObtuseFive.Ew_nonneg θ hL0.le
  have hvL : 0 < vL := by
    have h : 0 < vL * exp (-(cos θ / sin θ) * L) := by
      have : 0 ≤ uL * ObtuseFive.Ew θ L / (2 * sin θ) := by positivity
      have := hgs0; unfold gsD at this
      linarith
    exact pos_of_mul_pos_left h (exp_pos _).le
  exact ⟨hgs0, huL, hr2', hvL⟩

/-- **`g∗ < z(L)`** (the comparison argument, (16.16)). -/
theorem gs_lt_z :
    gsD θ L uL vL <
      zspd (-cos θ) (sin θ) (Xs (-cos θ) (sin θ) L L) (L1622.Y1 (-cos θ) (sin θ) L L) L := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, -⟩ := trig_Icc hθ
  have hs := hs0.ne'
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  obtain ⟨h1, -⟩ := lin_eqs hθ hL0 hL hu hv
  obtain ⟨-, huL, -, -⟩ := lin_signs hθ hL0 hL hu hv
  have hEc := ObtuseFive.continuous_Ew hs
  have hcmp := comparison hM
    (g := fun x => vL * exp (-(cos θ / sin θ) * x) - uL * ObtuseFive.Ew θ x / (2 * sin θ))
    (by fun_prop) ?_ ?_
  · exact hcmp
  · intro x hx
    have key : ∀ y, exp (-(-cos θ / sin θ) * y) *
        (vL * exp (-(cos θ / sin θ) * y) - uL * ObtuseFive.Ew θ y / (2 * sin θ)) =
        vL - uL / (2 * sin θ) * (exp (cos θ / sin θ * y) * ObtuseFive.Ew θ y) := by
      intro y
      have e : exp (cos θ / sin θ * y) * exp (-(cos θ / sin θ) * y) = 1 := by
        rw [← exp_add]; simp
      rw [show -(-cos θ / sin θ) * y = cos θ / sin θ * y by ring]
      linear_combination vL * e
    rw [key, key]
    have h := expEw_mono θ hx.2
    have h' : 0 ≤ uL / (2 * sin θ) := by positivity
    have := mul_le_mul_of_nonneg_left h h'
    linarith
  · have e : (fun x => (vL * exp (-(cos θ / sin θ) * x) -
        uL * ObtuseFive.Ew θ x / (2 * sin θ)) * sin x) =
        fun x => vL * (exp (-(cos θ / sin θ) * x) * sin x) -
          uL / (2 * sin θ) * (ObtuseFive.Ew θ x * sin x) := by
      funext x; ring
    rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← VDiag_eq hP]
    exact h1

/-- **`U_L > 0`.** -/
theorem UL_pos :
    0 < uL * exp (-(-cos θ / sin θ) * L) + (1 - -cos θ * UDiag θ L) / sin θ := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, -⟩ := trig_Icc hθ
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  obtain ⟨-, huL, -, -⟩ := lin_signs hθ hL0 hL hu hv
  obtain ⟨hU0, hU2⟩ := hP.X_cut hd
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  have hUeq : UDiag θ L = Xs (-cos θ) (sin θ) L L L := rfl
  have : 0 < 1 - -cos θ * UDiag θ L := by rw [hUeq]; nlinarith
  have := exp_pos (-(-cos θ / sin θ) * L)
  positivity

/-- **`V_L < 0`.** -/
theorem VL_neg :
    gsD θ L uL vL + (-cos θ * VDiag θ L - (1 + UDiag θ L) / 2) / sin θ < 0 := by
  have hP := prm_at hθ hL0 hL
  have h := gs_lt_z hθ hL0 hL hu hv
  have e : (-cos θ * VDiag θ L - (1 + UDiag θ L) / 2) / sin θ =
      -zspd (-cos θ) (sin θ) (Xs (-cos θ) (sin θ) L L) (L1622.Y1 (-cos θ) (sin θ) L L) L := by
    unfold zspd
    rw [VDiag_eq hP, show UDiag θ L = Xs (-cos θ) (sin θ) L L L from rfl]
    ring
  rw [e]
  linarith

/-- `g∗ < 1.61`. -/
theorem gs_lt : gsD θ L uL vL < 161 / 100 := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, hs2⟩ := trig_Icc hθ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  have hV : 2 / 3 < L1622.Y1 (-cos θ) (sin θ) L L L := by
    have := hM.V_gt
    simp only [FiveSofa.Moments.pw, le_refl, if_true] at this
    exact this
  obtain ⟨hU0, hU2⟩ := hP.X_cut hd
  have ha0 := hP.a_nonneg
  have h := gs_lt_z hθ hL0 hL hu hv
  have hz : zspd (-cos θ) (sin θ) (Xs (-cos θ) (sin θ) L L) (L1622.Y1 (-cos θ) (sin θ) L L) L <
      161 / 100 := by
    unfold zspd
    rw [div_lt_iff₀ hs0]
    have := mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ L1622.Y1 (-cos θ) (sin θ) L L L)
    linarith
  linarith

/-- `v_L ≤ 1.52 g∗`. -/
theorem vL_le : vL ≤ gsD θ L uL vL * (1 + 52 / 100) := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, hk0, -, hs2⟩ := trig_Icc hθ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hLle := hP.L_le
  obtain ⟨hgs0, huL, hr2, -⟩ := lin_signs hθ hL0 hL hu hv
  have hk : cos θ / sin θ ≤ 0 := by linarith
  have hex : exp (cos θ / sin θ * L) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith
  have hW := expEw_le hk hL0.le
  have e : vL = exp (cos θ / sin θ * L) * gsD θ L uL vL +
      uL / (2 * sin θ) * (exp (cos θ / sin θ * L) * ObtuseFive.Ew θ L) := by
    have e1 : exp (cos θ / sin θ * L) * exp (-(cos θ / sin θ) * L) = 1 := by
      rw [← exp_add]; simp
    unfold gsD
    linear_combination (-vL) * e1
  have h3 : uL / (2 * sin θ) * (exp (cos θ / sin θ * L) * ObtuseFive.Ew θ L) ≤
      uL / (2 * sin θ) * L := mul_le_mul_of_nonneg_left hW (by positivity)
  have h4 : uL / (2 * sin θ) * L ≤ gsD θ L uL vL * (52 / 100) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h6 : uL * L ≤ gsD θ L uL vL * L := mul_le_mul_of_nonneg_right hr2 hL0.le
    have h7 : gsD θ L uL vL * L ≤ gsD θ L uL vL * (52 / 100 * (2 * (117 / 125))) :=
      mul_le_mul_of_nonneg_left (by norm_num at hLle ⊢; linarith) hgs0.le
    have h8 : gsD θ L uL vL * (52 / 100 * (2 * (117 / 125))) ≤
        gsD θ L uL vL * (52 / 100) * (2 * sin θ) := by nlinarith
    linarith
  have h5 : exp (cos θ / sin θ * L) * gsD θ L uL vL ≤ gsD θ L uL vL := by nlinarith
  linarith

/-- **`Φ_L > -1/2`.** -/
theorem PhiL_gt {ΦL : ℝ}
    (hlam : (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
          Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ * ΦL =
        (sin θ * cos (PhiDiag θ L) + -cos θ * sin (PhiDiag θ L)) * uL -
          sin (PhiDiag θ L) * vL) :
    -1 / 2 < ΦL := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, hs2⟩ := trig_Icc hθ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  obtain ⟨hgs0, huL, -, hvL⟩ := lin_signs hθ hL0 hL hu hv
  have hgs1 := gs_lt hθ hL0 hL hu hv
  have hvb := vL_le hθ hL0 hL hu hv
  obtain ⟨hΦm, hΦe, -⟩ := PhiDiag_spec hθ hL0 hL
  have hA := hP.Aph_gt hd
  have hB := hP.Bph_ge hd
  obtain ⟨hlam2, hBs, -, -⟩ := phase_facts hs0 hA.le hB hΦm hΦe
  set Φ := PhiDiag θ L
  set A := Aph (-cos θ) (sin θ) L L with hAdef
  set B := Bph (-cos θ) (sin θ) L L
  set lam := (A * sin Φ + B * cos Φ) / sin θ with hlamdef
  have hsΦ0 : 0 ≤ sin Φ := sin_nonneg_of_nonneg_of_le_pi hΦm.1 (by linarith [pi_pos, hΦm.2])
  have hcΦ0 : 0 ≤ cos Φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hΦm.1], hΦm.2.le⟩
  have hu6 := hM.u_lt
  have hu0 := hP.uSol_pos hd
  have hA' : A - 1 / 2 = -cos θ + sin θ * (sin θ * uSol (-cos θ) (sin θ) L L) := by
    rw [hAdef, Aph]; ring
  have hsΦ : sin Φ ≤ 28 / 100 := by
    have h3a : sin θ * uSol (-cos θ) (sin θ) L L ≤ uSol (-cos θ) (sin θ) L L :=
      mul_le_of_le_one_left hu0.le hs1
    have h3b : sin θ * (sin θ * uSol (-cos θ) (sin θ) L L) ≤ sin θ * uSol (-cos θ) (sin θ) L L :=
      mul_le_of_le_one_left (by positivity) hs1
    have h4 : 2 * sin θ * sin Φ ≤ B * sin Φ := mul_le_mul_of_nonneg_right hB hsΦ0
    have h5 : 2 * (117 / 125) * sin Φ ≤ 2 * sin θ * sin Φ :=
      mul_le_mul_of_nonneg_right (by linarith) hsΦ0
    linarith
  have hv3 : vL < 245 / 100 := by nlinarith
  have hsv : sin Φ * vL < 1 := by nlinarith
  have hrhs : -1 < (sin θ * cos Φ + -cos θ * sin Φ) * uL - sin Φ * vL := by
    have : 0 ≤ (sin θ * cos Φ + -cos θ * sin Φ) * uL := by positivity
    linarith
  by_contra hc
  push Not at hc
  rw [← hlam] at hrhs
  nlinarith

end Signs

/-- **Lemma 16.2.3 (Variation with the length).** For `θ ∈ [π/2, θ₂]` and `0 < L ≤ θ₂/2`, along
`d = L` at fixed angle the functions `u`, `v`, `U`, `V`, `Φ` of `L` are differentiable at `L`,
with `U_L > 0 > V_L`, `u_L > 0`, `v_L > 0` and `Φ_L > -1/2`. -/
theorem lemma_16_2_3 {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {L : ℝ} (hL0 : 0 < L)
    (hL : L ≤ θ₂ / 2) :
    ∃ uL vL UL VL ΦL : ℝ,
      HasDerivAt (uDiag θ) uL L ∧ HasDerivAt (vDiag θ) vL L ∧ HasDerivAt (UDiag θ) UL L ∧
      HasDerivAt (VDiag θ) VL L ∧ HasDerivAt (PhiDiag θ) ΦL L ∧
      0 < UL ∧ VL < 0 ∧ 0 < uL ∧ 0 < vL ∧ -1 / 2 < ΦL := by
  obtain ⟨uL, hu⟩ := hasDerivAt_uDiag hθ hL0 hL
  obtain ⟨vL, hv⟩ := hasDerivAt_vDiag hθ hL0 hL
  obtain ⟨ΦL, hΦ, hlam⟩ := hasDerivAt_PhiDiag hθ hL0 hL hu hv
  obtain ⟨-, huL, -, hvL⟩ := lin_signs hθ hL0 hL hu hv
  exact ⟨uL, vL, _, _, ΦL, hu, hv, hasDerivAt_UDiag hθ hL0 hL hu hv,
    hasDerivAt_VDiag hθ hL0 hL hu hv, hΦ, UL_pos hθ hL0 hL hu hv, VL_neg hθ hL0 hL hu hv, huL,
    hvL, PhiL_gt hθ hL0 hL hu hv hlam⟩

/-- **Lemma 16.2.3, with `deriv`.** -/
theorem lemma_16_2_3_deriv {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {L : ℝ} (hL0 : 0 < L)
    (hL : L ≤ θ₂ / 2) :
    0 < deriv (UDiag θ) L ∧ deriv (VDiag θ) L < 0 ∧ 0 < deriv (uDiag θ) L ∧
      0 < deriv (vDiag θ) L ∧ -1 / 2 < deriv (PhiDiag θ) L := by
  obtain ⟨uL, vL, UL, VL, ΦL, hu, hv, hU, hV, hΦ, h1, h2, h3, h4, h5⟩ := lemma_16_2_3 hθ hL0 hL
  rw [hu.deriv, hv.deriv, hU.deriv, hV.deriv, hΦ.deriv]
  exact ⟨h1, h2, h3, h4, h5⟩

end AngledSofa.Paper.L1623
