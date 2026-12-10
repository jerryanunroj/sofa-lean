import SofaProof.Paper.Ch16_L1623
import SofaProof.Theta3.Speed

/-!
# Lemma 16.4.1, part 1: the excess time and its length derivative

Section 16.4.1 (the obtuse junction): on the diagonal `d = L` the middle arms start at `(U, V)`.
With `e = 1/2 - a` and `Q(z) = 1 - e + e z²` (`Theta3.Q3`, since `1 - e = 1/2 + a`), the time to
equality and the excess over the available angle are

`Z = 1 + (V - U)/(1 + 2eU)`, `h(U, V) = s J₃(Z)`, `S = Φ + L + h - H∗` with `H∗ = θ/2`,

where `J₃(z) = ∫₁^z dw/Q(w)` (`Theta3.J3`). Here `ZDiag θ L` is `Z` and `SDiag θ L` is `S`
along `d = L`, in the notation of `Ch16_L1623.lean`.

* `hasDerivAt_J3`: `J₃' = 1/Q`.
* `flow_identity`: the derivative of the elapsed time cancels the middle flow:
  `1 + s Z'/Q(Z) = h_V [g∗ - ρ (e^{-kL} u_L + (1 - V)/(2s))]`, with
  `h_V = s/((1 + 2eU) Q(Z))` and `ρ = (1 + 2eV)/(1 + 2eU)`, for
  `U_L = e^{-kL} u_L + (1 - aU)/s` and `V_L = g∗ + (aV - (1 + U)/2)/s`. This is the formula
  for `S_L` in the proof of Lemma 16.4.1.
* `DQ_eq`: `(1 + 2eU) Q(Z) = 1 + 2eV + e(V - U)²/(1 + 2eU)`.
* `hasDerivAt_SDiag`: `S_L = Φ_L + h_V [g∗ - ρ (e^{-kL} u_L + (1 - V)/(2s))]`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1641

open Real Set Filter Topology AngledSofa.Paper.L1622 AngledSofa.Paper.L1623

/-- `e = 1/2 - a = 1/2 + cos θ`. -/
def eD (θ : ℝ) : ℝ := 1 / 2 + cos θ

/-- The time to equality `Z = 1 + (V - U)/(1 + 2eU)` along `d = L`. -/
def ZDiag (θ L : ℝ) : ℝ := 1 + (VDiag θ L - UDiag θ L) / (1 + 2 * eD θ * UDiag θ L)

/-- The excess time `S = Φ + L + s J₃(Z) - H∗` along `d = L` (Section 16.4.1). -/
def SDiag (θ L : ℝ) : ℝ := PhiDiag θ L + L + sin θ * Theta3.J3 θ (ZDiag θ L) - θ / 2

theorem Q3_eq (θ w : ℝ) : Theta3.Q3 θ w = (1 / 2 + -cos θ) + eD θ * w ^ 2 := by
  unfold Theta3.Q3 ThreePhaseMatch.bb ThreePhaseMatch.dd eD; ring

theorem Q3_pos {θ : ℝ} (he : 0 ≤ eD θ) (ha : 0 ≤ -cos θ) (w : ℝ) : 0 < Theta3.Q3 θ w := by
  rw [Q3_eq]; positivity

/-- **`J₃' = 1/Q`.** -/
theorem hasDerivAt_J3 {θ : ℝ} (he : 0 ≤ eD θ) (ha : 0 ≤ -cos θ) (w : ℝ) :
    HasDerivAt (Theta3.J3 θ) (1 / Theta3.Q3 θ w) w := by
  have hc : Continuous fun w => 1 / Theta3.Q3 θ w := by
    refine continuous_const.div ?_ fun w => (Q3_pos he ha w).ne'
    unfold Theta3.Q3; fun_prop
  exact (hc.integral_hasStrictDerivAt 1 w).hasDerivAt

/-- `(1 + 2eU) Q(Z) = 1 + 2eV + e(V - U)²/(1 + 2eU)`. -/
theorem DQ_eq {a e U V : ℝ} (he : e = 1 / 2 - a) (hD : 1 + 2 * e * U ≠ 0) :
    (1 + 2 * e * U) * ((1 / 2 + a) + e * (1 + (V - U) / (1 + 2 * e * U)) ^ 2) =
      1 + 2 * e * V + e * (V - U) ^ 2 / (1 + 2 * e * U) := by
  rw [show (1 / 2 + a) = 1 - e by linarith]
  field_simp
  ring

/-- **The flow identity** (proof of Lemma 16.4.1). -/
theorem flow_identity {s a e U V EuL gs Q : ℝ} (hs : s ≠ 0) (he : e = 1 / 2 - a)
    (hD : 1 + 2 * e * U ≠ 0) (hQ : Q = (1 / 2 + a) + e * (1 + (V - U) / (1 + 2 * e * U)) ^ 2)
    (hQ0 : Q ≠ 0) :
    1 + s * (1 / Q) *
        (((gs + (a * V - (1 + U) / 2) / s) - (EuL + (1 - a * U) / s)) / (1 + 2 * e * U) -
          (V - U) * (2 * e * (EuL + (1 - a * U) / s)) / (1 + 2 * e * U) ^ 2) =
      s / ((1 + 2 * e * U) * Q) *
        (gs - (1 + 2 * e * V) / (1 + 2 * e * U) * (EuL + (1 - V) / (2 * s))) := by
  set D := 1 + 2 * e * U with hDdef
  set X := ((gs + (a * V - (1 + U) / 2) / s) - (EuL + (1 - a * U) / s)) / D -
    (V - U) * (2 * e * (EuL + (1 - a * U) / s)) / D ^ 2 with hX
  set Y := gs - (1 + 2 * e * V) / D * (EuL + (1 - V) / (2 * s)) with hY
  have e1 : 1 + s * (1 / Q) * X = (Q + s * X) / Q := by field_simp
  have e2 : s / (D * Q) * Y = (s * Y / D) / Q := by field_simp
  rw [e1, e2]
  congr 1
  rw [eq_div_iff hD, hQ, hX, hY]
  have ha : a = 1 / 2 - e := by linarith
  subst ha
  field_simp
  ring

/-- **The length derivative of the excess time.** -/
theorem hasDerivAt_SDiag {θ L UL VL ΦL : ℝ} (he : 0 ≤ eD θ) (ha : 0 ≤ -cos θ)
    (hD : 1 + 2 * eD θ * UDiag θ L ≠ 0)
    (hU : HasDerivAt (UDiag θ) UL L) (hV : HasDerivAt (VDiag θ) VL L)
    (hΦ : HasDerivAt (PhiDiag θ) ΦL L) :
    HasDerivAt (SDiag θ)
      (ΦL + 1 + sin θ * (1 / Theta3.Q3 θ (ZDiag θ L) *
        ((VL - UL) / (1 + 2 * eD θ * UDiag θ L) -
          (VDiag θ L - UDiag θ L) * (2 * eD θ * UL) / (1 + 2 * eD θ * UDiag θ L) ^ 2))) L := by
  have hDd : HasDerivAt (fun y => 1 + 2 * eD θ * UDiag θ y) (2 * eD θ * UL) L := by
    simpa using (hU.const_mul (2 * eD θ)).const_add 1
  have hq := (hV.sub hU).div hDd hD
  have hZ : HasDerivAt (ZDiag θ)
      (((VL - UL) * (1 + 2 * eD θ * UDiag θ L) - (VDiag θ L - UDiag θ L) * (2 * eD θ * UL)) /
        (1 + 2 * eD θ * UDiag θ L) ^ 2) L := hq.const_add 1
  have hJ := (hasDerivAt_J3 he ha (ZDiag θ L)).comp L hZ
  have h := (((hΦ.add (hasDerivAt_id L)).add (hJ.const_mul (sin θ))).sub_const (θ / 2))
  refine h.congr_deriv ?_
  field_simp

end AngledSofa.Paper.L1641
