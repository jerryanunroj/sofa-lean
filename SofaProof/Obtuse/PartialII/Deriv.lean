import SofaProof.Obtuse.PartialII.Result

/-!
# Lemma 18.6.1: the derivative of `Q*_II` in the deficit

`lem1861 : Lem1861`: on `[0, γ)`, `∂_ε Q*_II(θ, ε) = −¼ [s² ϱ_A(0)² − tan²(ε/2)]`.

The paper differentiates the signed area of the stationary curve geometrically (only the two
inclined segments contribute, by the balanced variation lemma). Here we differentiate the
explicit formula (18.3) directly. After the substitutions `sin γ̄ = s cos(ε/2) + c sin(ε/2)`,
`cos γ̄ = −c cos(ε/2) + s sin(ε/2)` and `ν = (2 + c)/(χ s)`, the claim is a polynomial identity
modulo `sin² + cos² = 1` (three times), `χ² (2 − c) = 2 + c` and the definition of `χ N₂`
(`deriv_alg`; the certificate was computed by multivariate division).

We also prove `chiN2II_pos`: `χ N₂ > 0` on `[0, γ)` (part of Lemma 17.7.2, "Signs of the endpoint
coefficients", used by Section 18.5).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set

/-- The algebraic core of Lemma 18.6.1. -/
theorem deriv_alg (c s χ cX sX ct st ν N : ℝ) (hs : s ≠ 0) (hχ : χ ≠ 0) (hct : ct ≠ 0)
    (h2 : 2 + c ≠ 0) (hN : N = 2 * (cX + χ * sX) * (s * ct + c * st) + (cX - χ * sX) * st)
    (hN0 : N ≠ 0) (ht : st ^ 2 + ct ^ 2 = 1) (hX : sX ^ 2 + cX ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hchi : χ ^ 2 * (2 - c) = 2 + c) (hν : ν = (2 + c) / χ / s) :
    -(1 / (2 + c)) + 2 * (3 * (1 / (2 + c)) * (((s * ct + c * st) / 2) * N -
        (-c * ct + s * st) * (2 * (ν / 2 * sX - χ * (ν / 2 * cX)) * (s * ct + c * st) +
          2 * (cX + χ * sX) * (-(-c * ct + s * st) / 2) + (ν / 2 * sX + χ * (ν / 2 * cX)) * st +
          (cX - χ * sX) * (ct / 2))) / (s * N ^ 2) * sX +
        3 * (1 / (2 + c)) * (-c * ct + s * st) / (s * N) * (cX * (-(ν / 2)))) / ν +
      (1 / (2 * ct ^ 2) + s * (3 * (1 / (2 + c)) * (((s * ct + c * st) / 2) * N -
        (-c * ct + s * st) * (2 * (ν / 2 * sX - χ * (ν / 2 * cX)) * (s * ct + c * st) +
          2 * (cX + χ * sX) * (-(-c * ct + s * st) / 2) + (ν / 2 * sX + χ * (ν / 2 * cX)) * st +
          (cX - χ * sX) * (ct / 2))) / (s * N ^ 2) * (cX - χ * sX) +
        3 * (1 / (2 + c)) * (-c * ct + s * st) / (s * N) * (ν / 2 * sX + χ * (ν / 2 * cX)))) / 2 =
      -(1 / 4) * ((s * (1 / (2 + c) + 3 * (1 / (2 + c)) * (-c * ct + s * st) / (s * N) *
        (cX - χ * sX))) ^ 2 - (st / ct) ^ 2) := by
  subst hν
  rw [← sub_eq_zero]
  field_simp
  linear_combination (-4*N*c^2*χ*s*st^2 + 4*N*c^2*χ*s - 16*N*c*χ*ct^2*s - 16*N*c*χ*s*st^2 +
    16*N*c*χ*s + 4*N*χ*ct^2*s^3 - 32*N*χ*ct^2*s - 16*N*χ*s*st^2 + 16*N*χ*s - 12*c^3*cX*χ*ct^3 -
    8*c^3*cX*χ*s*st^3 + 8*c^3*cX*χ*s*st - 8*c^3*χ^2*s*sX*st^3 + 8*c^3*χ^2*s*sX*st - 12*c^3*ct^3*sX -
    8*c^2*cX*χ*ct^2*s*st - 8*c^2*cX*χ*ct*s^2*st^2 + 8*c^2*cX*χ*ct*s^2 - 36*c^2*cX*χ*s*st^3 +
    36*c^2*cX*χ*s*st - 44*c^2*χ^2*ct^2*s*sX*st - 8*c^2*χ^2*ct*s^2*sX*st^2 + 8*c^2*χ^2*ct*s^2*sX -
    28*c^2*χ^2*s*sX*st^3 + 28*c^2*χ^2*s*sX*st - 48*c^2*ct^3*sX + 12*c^2*ct^2*s*sX*st -
    44*c*cX*χ*ct^3*s^2 + 48*c*cX*χ*ct^3 + 8*c*cX*χ*ct^2*s^3*st - 56*c*cX*χ*ct^2*s*st -
    32*c*cX*χ*ct*s^2*st^2 + 32*c*cX*χ*ct*s^2 - 48*c*cX*χ*s*st^3 + 48*c*cX*χ*s*st -
    20*c*χ^2*ct^3*s^2*sX + 8*c*χ^2*ct^2*s^3*sX*st - 24*c*χ^2*ct^2*s*sX*st - 32*c*χ^2*ct*s^2*sX*st^2
    + 32*c*χ^2*ct*s^2*sX - 16*c*χ^2*s*sX*st^3 + 16*c*χ^2*s*sX*st - 48*c*ct^3*sX + 48*c*ct^2*s*sX*st
    + 8*cX*χ*ct^3*s^4 - 40*cX*χ*ct^3*s^2 + 28*cX*χ*ct^2*s^3*st - 80*cX*χ*ct^2*s*st -
    32*cX*χ*ct*s^2*st^2 + 32*cX*χ*ct*s^2 - 16*cX*χ*s*st^3 + 16*cX*χ*s*st + 8*χ^2*ct^3*s^4*sX -
    40*χ^2*ct^3*s^2*sX - 28*χ^2*ct^2*s^3*sX*st + 32*χ^2*ct^2*s*sX*st - 32*χ^2*ct*s^2*sX*st^2 +
    32*χ^2*ct*s^2*sX + 16*χ^2*s*sX*st^3 - 16*χ^2*s*sX*st + 48*ct^2*s*sX*st) * hN +
    (16*c^4*cX^2*χ*ct^2*s - 16*c^4*cX^2*χ*s*st^2 + 32*c^4*cX*χ^2*ct^2*s*sX - 32*c^4*cX*χ^2*s*sX*st^2
    + 16*c^4*χ^3*ct^2*s*sX^2 - 16*c^4*χ^3*s*sX^2*st^2 + 88*c^3*cX^2*χ*ct^2*s -
    32*c^3*cX^2*χ*ct*s^2*st - 80*c^3*cX^2*χ*s*st^2 - 64*c^3*cX*χ^2*ct*s^2*sX*st -
    128*c^3*cX*χ^2*s*sX*st^2 - 40*c^3*χ^3*ct^2*s*sX^2 - 32*c^3*χ^3*ct*s^2*sX^2*st -
    48*c^3*χ^3*s*sX^2*st^2 + 48*c^3*χ*ct^2*s*sX^2 + 96*c^2*cX^2*χ*ct^2*s - 144*c^2*cX^2*χ*ct*s^2*st
    - 132*c^2*cX^2*χ*s*st^2 - 64*c^2*cX*χ^2*ct^2*s*sX - 256*c^2*cX*χ^2*ct*s^2*sX*st -
    120*c^2*cX*χ^2*s*sX*st^2 - 112*c^2*χ^3*ct*s^2*sX^2*st - 4*c^2*χ^3*s*sX^2*st^2 +
    96*c^2*χ*ct^2*s*sX^2 + 24*c*cX^2*χ*ct^2*s^3 - 88*c*cX^2*χ*ct^2*s - 192*c*cX^2*χ*ct*s^2*st -
    80*c*cX^2*χ*s*st^2 - 128*c*cX*χ^2*ct^2*s^3*sX - 256*c*cX*χ^2*ct*s^2*sX*st +
    32*c*cX*χ^2*s*sX*st^2 - 152*c*χ^3*ct^2*s^3*sX^2 + 40*c*χ^3*ct^2*s*sX^2 - 64*c*χ^3*ct*s^2*sX^2*st
    + 48*c*χ^3*s*sX^2*st^2 - 48*c*χ*ct^2*s*sX^2 + 48*cX^2*χ*ct^2*s^3 - 112*cX^2*χ*ct^2*s -
    64*cX^2*χ*ct*s^2*st - 16*cX^2*χ*s*st^2 - 160*cX*χ^2*ct^2*s^3*sX + 32*cX*χ^2*ct^2*s*sX +
    32*cX*χ^2*s*sX*st^2 + 48*χ^3*ct^2*s^3*sX^2 - 16*χ^3*ct^2*s*sX^2 + 64*χ^3*ct*s^2*sX^2*st -
    16*χ^3*s*sX^2*st^2 - 96*χ*ct^2*s*sX^2) * ht + (-16*c^4*χ^3*ct^4*s + 16*c^4*χ^3*ct^2*s -
    48*c^4*χ*ct^3*st + 16*c^3*χ^3*ct^4*s + 32*c^3*χ^3*ct^3*s^2*st - 40*c^3*χ^3*ct^2*s -
    96*c^3*χ*ct^4*s - 96*c^3*χ*ct^3*st + 48*c^3*χ*ct^2*s + 96*c^2*χ^3*ct^4*s +
    32*c^2*χ^3*ct^3*s^2*st + 16*c^2*χ^3*ct^2*s^3 - 192*c^2*χ*ct^4*s + 48*c^2*χ*ct^3*s^2*st +
    48*c^2*χ*ct^3*st + 96*c^2*χ*ct^2*s + 112*c*χ^3*ct^4*s^3 - 64*c*χ^3*ct^4*s + 32*c*χ^3*ct^3*s^4*st
    - 224*c*χ^3*ct^3*s^2*st - 88*c*χ^3*ct^2*s^3 + 40*c*χ^3*ct^2*s + 48*c*χ*ct^4*s +
    96*c*χ*ct^3*s^2*st + 96*c*χ*ct^3*st - 48*c*χ*ct^2*s + 16*χ^3*ct^4*s^5 - 128*χ^3*ct^4*s^3 +
    16*χ^3*ct^4*s - 64*χ^3*ct^3*s^4*st + 64*χ^3*ct^3*s^2*st + 112*χ^3*ct^2*s^3 - 16*χ^3*ct^2*s +
    96*χ*ct^4*s - 96*χ*ct^2*s) * hX + (16*c^2*cX^2*χ^3*ct^4*s - 96*c^2*cX^2*χ^3*ct^3*st -
    16*c^2*cX^2*χ^3*ct^2*s - 16*c^2*cX^2*χ*ct^4*s - 96*c^2*cX^2*χ*ct^3*st + 16*c^2*cX^2*χ*ct^2*s -
    32*c^2*cX*χ^2*ct^4*s*sX + 32*c^2*cX*χ^2*ct^2*s*sX - 16*c^2*χ^3*ct^4*s + 96*c^2*χ^3*ct^3*st +
    16*c^2*χ^3*ct^2*s + 48*c^2*χ*ct^3*st - 112*c*cX^2*χ^3*ct^4*s - 32*c*cX^2*χ^3*ct^3*s^2*st +
    192*c*cX^2*χ^3*ct^3*st + 88*c*cX^2*χ^3*ct^2*s - 112*c*cX^2*χ*ct^4*s + 32*c*cX^2*χ*ct^3*s^2*st -
    192*c*cX^2*χ*ct^3*st + 88*c*cX^2*χ*ct^2*s + 64*c*cX*χ^2*ct^3*s^2*sX*st + 112*c*χ^3*ct^4*s +
    32*c*χ^3*ct^3*s^2*st - 192*c*χ^3*ct^3*st - 88*c*χ^3*ct^2*s + 96*c*χ*ct^3*st -
    16*cX^2*χ^3*ct^4*s^3 + 112*cX^2*χ^3*ct^4*s + 64*cX^2*χ^3*ct^3*s^2*st - 112*cX^2*χ^3*ct^2*s +
    16*cX^2*χ*ct^4*s^3 - 112*cX^2*χ*ct^4*s + 64*cX^2*χ*ct^3*s^2*st + 112*cX^2*χ*ct^2*s +
    32*cX*χ^2*ct^4*s^3*sX + 32*cX*χ^2*ct^4*s*sX - 32*cX*χ^2*ct^2*s*sX + 16*χ^3*ct^4*s^3 -
    112*χ^3*ct^4*s - 64*χ^3*ct^3*s^2*st + 112*χ^3*ct^2*s) * hsc + (-96*c^3*cX^2*χ*ct^3*st +
    96*c^3*χ*ct^3*st - 96*c^2*cX^2*χ*ct^4*s + 48*c^2*cX^2*χ*ct^2*s + 96*c^2*χ*ct^4*s -
    48*c^2*χ*ct^2*s + 96*c*cX^2*χ*ct^3*st - 96*c*χ*ct^3*st + 48*cX^2*χ*ct^4*s - 48*cX^2*χ*ct^2*s -
    48*χ*ct^4*s + 48*χ*ct^2*s) * hchi

variable {θ ε : ℝ}

/-- `0 < X_ϰ ≤ X ≤ π/2` for `0 ≤ ε < γ`. -/
theorem XkII_mem (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < XkII θ ε ∧ XkII θ ε ≤ π / 2 := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hν := h.ν_pos
  refine ⟨by unfold XkII; have := mul_pos hν (by linarith : (0 : ℝ) < π - θ - ε); linarith, ?_⟩
  refine le_trans ?_ h.X_le_pi_div_two
  rw [XkII, ← h.ν_mul_half_gamma]
  nlinarith

/-- `sin γ̄ = s cos(ε/2) + c sin(ε/2)`. -/
theorem sin_gbarII : sin (gbarII θ ε) = sin θ * cos (ε / 2) + cos θ * sin (ε / 2) := by
  rw [gbarII, show π - θ - ε / 2 = (π - θ) - ε / 2 by ring, sin_sub, sin_pi_sub, cos_pi_sub]
  ring

/-- `cos γ̄ = −c cos(ε/2) + s sin(ε/2)`. -/
theorem cos_gbarII : cos (gbarII θ ε) = -cos θ * cos (ε / 2) + sin θ * sin (ε / 2) := by
  rw [gbarII, show π - θ - ε / 2 = (π - θ) - ε / 2 by ring, cos_sub, sin_pi_sub, cos_pi_sub]

/-- `χ N₂ > 0` for `0 ≤ ε < γ` (Section 18.5; the sign `N₂ > 0` of the endpoint coefficients). -/
theorem chiN2II_pos (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < chiN2II θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0 hε1
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith [pi_pos])
  have hcX : 0 ≤ cos (XkII θ ε) := cos_nonneg_of_mem_Icc ⟨by linarith, hX1⟩
  have hχ := h.χ_pos
  have hPp : 0 < PhiPlusII θ ε := by unfold PhiPlusII; nlinarith [mul_pos hχ hsX]
  have hPm : -PhiPlusII θ ε ≤ PhiMinusII θ ε := by unfold PhiPlusII PhiMinusII; linarith
  have hpi := pi_pos
  have ht0 : 0 ≤ sin (ε / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hg : 0 < sin (gbarII θ ε) := sin_pos_of_pos_of_lt_pi (by unfold gbarII; linarith)
    (by unfold gbarII; linarith)
  have hle : sin (ε / 2) ≤ sin (gbarII θ ε) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by unfold gbarII; linarith)
      (by unfold gbarII; linarith)
  unfold chiN2II
  nlinarith [mul_le_mul_of_nonneg_right hPm ht0, mul_pos hPp hg,
    mul_le_mul_of_nonneg_left hle hPp.le]

theorem ν_eq (h0 : π / 2 < θ) (h1 : θ < π) :
    Teardrop.ν θ = (2 + cos θ) / Teardrop.χ θ / sin θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have := h.χ_pos.ne'
  have := h.sin_pos.ne'
  rw [Teardrop.ν, ← Teardrop.sigmaHat_mul_χ θ]
  field_simp

theorem chi_rel (θ : ℝ) : Teardrop.χ θ ^ 2 * (2 - cos θ) = 2 + cos θ := by
  have h1 := Teardrop.two_sub_cos_pos θ
  have h2 := Teardrop.two_add_cos_pos θ
  rw [Teardrop.χ, sq_sqrt (div_nonneg h2.le h1.le)]
  field_simp

/-- **Lemma 18.6.1** at one deficit. -/
theorem hasDerivAt_QstarII (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    HasDerivAt (QstarII θ) (-(1 / 4) * ((sin θ * rhoA0II θ ε) ^ 2 - tan (ε / 2) ^ 2)) ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  set c := cos θ with hc
  set s := sin θ with hs
  set χ := Teardrop.χ θ with hχd
  set ν := Teardrop.ν θ with hνd
  have hs0 : s ≠ 0 := h.sin_pos.ne'
  have hχ0 : χ ≠ 0 := h.χ_pos.ne'
  have hν0 : ν ≠ 0 := h.ν_pos.ne'
  have h20 : 2 + c ≠ 0 := (Teardrop.two_add_cos_pos θ).ne'
  have hct : cos (ε / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hN0 : chiN2II θ ε ≠ 0 := (chiN2II_pos h0 h1 hε0 hε1).ne'
  -- the pieces
  have dX : ∀ e, HasDerivAt (XkII θ) (-(ν / 2)) e := fun e =>
    ((((hasDerivAt_id e).const_sub (π - θ)).const_mul ν).div_const 2).congr_deriv (by ring)
  have dh : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) ε := (hasDerivAt_id ε).div_const 2
  have dg : HasDerivAt (gbarII θ) (-(1 / 2)) ε :=
    ((hasDerivAt_id ε).div_const 2 |>.const_sub (π - θ)).congr_deriv (by ring)
  have dcX := (dX ε).cos
  have dsX := (dX ε).sin
  have dPp : HasDerivAt (PhiPlusII θ)
      (ν / 2 * sin (XkII θ ε) - χ * (ν / 2 * cos (XkII θ ε))) ε :=
    (dcX.add (dsX.const_mul χ)).congr_deriv (by ring)
  have dPm : HasDerivAt (PhiMinusII θ)
      (ν / 2 * sin (XkII θ ε) + χ * (ν / 2 * cos (XkII θ ε))) ε :=
    (dcX.sub (dsX.const_mul χ)).congr_deriv (by ring)
  have dsg := dg.sin
  have dcg := dg.cos
  have dst := dh.sin
  have dcthalf := dh.cos
  have dN : HasDerivAt (chiN2II θ)
      (2 * (ν / 2 * sin (XkII θ ε) - χ * (ν / 2 * cos (XkII θ ε))) * sin (gbarII θ ε) +
        2 * PhiPlusII θ ε * (-cos (gbarII θ ε) / 2) +
        (ν / 2 * sin (XkII θ ε) + χ * (ν / 2 * cos (XkII θ ε))) * sin (ε / 2) +
        PhiMinusII θ ε * (cos (ε / 2) / 2)) ε :=
    (((dPp.const_mul 2).mul dsg).add (dPm.mul dst)).congr_deriv (by ring)
  have dm : HasDerivAt (mII θ)
      (3 * (1 / (2 + c)) * ((sin (gbarII θ ε) / 2) * chiN2II θ ε - cos (gbarII θ ε) *
        (2 * (ν / 2 * sin (XkII θ ε) - χ * (ν / 2 * cos (XkII θ ε))) * sin (gbarII θ ε) +
        2 * PhiPlusII θ ε * (-cos (gbarII θ ε) / 2) +
        (ν / 2 * sin (XkII θ ε) + χ * (ν / 2 * cos (XkII θ ε))) * sin (ε / 2) +
        PhiMinusII θ ε * (cos (ε / 2) / 2))) / (s * chiN2II θ ε ^ 2)) ε := by
    have := (dcg.const_mul (3 * (1 / (2 + c)))).div (dN.const_mul s) (mul_ne_zero hs0 hN0)
    refine this.congr_deriv ?_
    field_simp
  have dtan : HasDerivAt (fun e : ℝ => tan (e / 2)) (1 / (2 * cos (ε / 2) ^ 2)) ε := by
    have := (hasDerivAt_tan hct).comp ε dh
    exact this.congr_deriv (by field_simp)
  have dρ := (dm.mul dPm).const_add (1 / (2 + c))
  have dQ := ((((hasDerivAt_id ε).const_sub (π - θ)).div_const (2 + c)).add
    (((dm.const_mul 2).div_const ν).mul dsX)).add ((dtan.add (dρ.const_mul s)).div_const 2)
  refine dQ.congr_deriv ?_
  -- reduce to `deriv_alg`
  have hN : chiN2II θ ε = 2 * (cos (XkII θ ε) + χ * sin (XkII θ ε)) *
      (s * cos (ε / 2) + c * sin (ε / 2)) +
      (cos (XkII θ ε) - χ * sin (XkII θ ε)) * sin (ε / 2) := by
    rw [chiN2II, PhiPlusII, PhiMinusII, sin_gbarII]
  have hν : ν = (2 + c) / χ / s := ν_eq h0 h1
  have hchi : χ ^ 2 * (2 - c) = 2 + c := chi_rel θ
  have key := deriv_alg c s χ (cos (XkII θ ε)) (sin (XkII θ ε)) (cos (ε / 2)) (sin (ε / 2)) ν
    (chiN2II θ ε) hs0 hχ0 hct h20 hN hN0 (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)
    (sin_sq_add_cos_sq θ) hchi hν
  rw [sin_gbarII, cos_gbarII] at *
  rw [rhoA0II, mII, PhiMinusII, cos_gbarII, tan_eq_sin_div_cos, ← key]
  simp only [PhiPlusII]
  ring

/-- **Lemma 18.6.1**. -/
theorem lem1861 : Lem1861 := fun _ h0 h1 _ hε => hasDerivAt_QstarII h0 h1 hε.1 hε.2

end AngledSofa.Obtuse
