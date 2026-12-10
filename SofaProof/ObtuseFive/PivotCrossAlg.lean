import SofaProof.ObtuseFive.PivotCrossDeriv

/-!
# The crossing derivative at a root: the flow cancellation (Lemma 16.4.1)

In the proof of Lemma 16.4.1, "along the middle flow the time remaining decreases at unit
speed ... hence the derivative of the elapsed time `L` cancels the part of `(U_L, V_L)` due to
this flow". Here this is an algebraic identity at a root of the junction (`cross_identity`):
with `U = (f - τ)/s`, `V = (g - τ)/s`, `P = 1 + e (U + V)`, `e = c + 1/2`, `C = C₀(ξ)`,
`S = S₁(ξ)`, `g_* = e^{-k L} v_L - E(L) u_L/(2s)` (the variation of `Y` at `L`),

  `crossK = -s W`,   `W = (P/C) Φ_L + (s C - e S) g_* - (s C + e S) (e^{k L} u_L + (1 - V)/(2s))`.

The proof uses only the junction `J = 0`, `C₀² - κ₃² S₁² = 1`, `τ s = 1 - c` and
`s² + c² = 1`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set

/-- The derivative of the junction along a curve, in abstract variables. -/
def jdA (s c τ κ C S f g f' g' x' : ℝ) : ℝ :=
  (f' - g') * s * C + (f - g) * s * (κ * S * x') + C * x' * ((c + 1 / 2) * (f + g) + τ - s) +
    S * ((c + 1 / 2) * (f' + g'))

/-- The quantity `W` with `crossK = -s W`, in abstract variables. -/
def WA (s c τ C S f g Φ uL vL E eL eLm : ℝ) : ℝ :=
  (1 + (c + 1 / 2) * ((f - τ) / s + (g - τ) / s)) / C * Φ +
    (s * C - (c + 1 / 2) * S) * (eLm * vL - E * uL / (2 * s)) -
    (s * C + (c + 1 / 2) * S) * (eL * uL + (1 - (g - τ) / s) / (2 * s))

theorem jder_eq_jdA (θ f g ξ f' g' ξ' : ℝ) :
    jder θ f g ξ f' g' ξ' = jdA (sin θ) (cos θ) (tan (θ / 2)) (kappa3Sq θ) (C₀ θ ξ) (S₁ θ ξ)
      f g f' g' ξ' := rfl

/-- The flow identity in normalized variables. -/
theorem flow_norm {s c κ U V C S : ℝ} (hκ : κ * (4 * s ^ 2) = 4 * c ^ 2 - 1)
    (hCS : C ^ 2 - κ * S ^ 2 = 1) (hr : s * (U - V) * C + S * (1 + (c + 1 / 2) * (U + V)) = 0) :
    -s * (1 + (c + 1 / 2) * (U + V)) + ((1 + c * U) - (-c * V - (1 + U) / 2)) * s * C ^ 2 +
        S * (c + 1 / 2) * C * ((1 + c * U) + (-c * V - (1 + U) / 2)) =
      C * (s * C + (c + 1 / 2) * S) * (1 - V) / 2 := by
  linear_combination κ * s * S * hr + s * (1 + (c + 1 / 2) * (U + V)) * hCS +
    (C * S * (V - U) / 4) * hκ

/-- **The flow cancellation**: `crossK = -s W` at a root of the junction. -/
theorem cross_identity {s c τ κ C S f g Φ uL vL E eL eLm : ℝ} (hs : s ≠ 0) (hC : C ≠ 0)
    (hτ : τ * s = 1 - c) (hsc : s ^ 2 + c ^ 2 = 1) (hκ : κ * (4 * s ^ 2) = 4 * c ^ 2 - 1)
    (hCS : C ^ 2 - κ * S ^ 2 = 1)
    (hroot : (f - g) * s * C + S * ((c + 1 / 2) * (f + g) + τ - s) = 0) :
    Φ * jdA s c τ κ C S f g 0 0 (-1) +
        jdA s c τ κ C S f g (c / s * f + τ / s)
          (-(c / s) * g + (1 / 2 - τ / (2 * s) - f / (2 * s))) (-1) +
        uL * jdA s c τ κ C S f g (s * eL) (-(E / 2)) 0 +
        vL * jdA s c τ κ C S f g 0 (s * eLm) 0 =
      -s * WA s c τ C S f g Φ uL vL E eL eLm := by
  have hτ2 : τ * (1 + c) = s := by
    have h : s * (τ * (1 + c) - s) = 0 := by linear_combination (1 + c) * hτ - hsc
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  obtain ⟨U, rfl⟩ : ∃ U, f = τ + s * U := ⟨(f - τ) / s, by field_simp; ring⟩
  obtain ⟨V, rfl⟩ : ∃ V, g = τ + s * V := ⟨(g - τ) / s, by field_simp; ring⟩
  have hU : (τ + s * U - τ) / s = U := by field_simp; ring
  have hV : (τ + s * V - τ) / s = V := by field_simp; ring
  set P := 1 + (c + 1 / 2) * (U + V) with hP
  have hB : (c + 1 / 2) * (τ + s * U + (τ + s * V)) + τ - s = s * P := by
    rw [hP]; linear_combination 2 * hτ2
  have hr : s * (U - V) * C + S * P = 0 := by
    have h : s * (s * (U - V) * C + S * P) = 0 := by
      rw [← hroot, hB]; ring
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · exact h
  have hfd : c / s * (τ + s * U) + τ / s = 1 + c * U := by
    field_simp; linear_combination hτ2
  have hgd : -(c / s) * (τ + s * V) + (1 / 2 - τ / (2 * s) - (τ + s * U) / (2 * s)) =
      -c * V - (1 + U) / 2 := by
    field_simp; linear_combination (-2 : ℝ) * hτ2
  have hfl := flow_norm hκ hCS (by rw [← hP]; exact hr)
  rw [← hP] at hfl
  -- `C · J_ξ = s P`
  have hJ : C * ((τ + s * U - (τ + s * V)) * s * (κ * S) + C * (s * P)) = s * P := by
    linear_combination (κ * S * s) * hr + s * P * hCS
  have hJ' : (τ + s * U - (τ + s * V)) * s * (κ * S) + C * (s * P) = s * P / C := by
    rw [eq_div_iff hC, mul_comm]; exact hJ
  have hX : (1 + c * U - (-c * V - (1 + U) / 2)) * s * C +
      S * (c + 1 / 2) * (1 + c * U + (-c * V - (1 + U) / 2)) =
      s * P / C + (s * C + (c + 1 / 2) * S) * (1 - V) / 2 := by
    rw [div_add' _ _ _ hC, eq_div_iff hC]
    linear_combination hfl
  unfold jdA WA
  rw [hfd, hgd, hU, hV, hB, ← hP]
  linear_combination (norm := skip) (-(Φ + 1)) * hJ' + hX
  field_simp
  ring

end AngledSofa.ObtuseFive
