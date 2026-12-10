import SofaProof.Paper.Ch16_L1623Diag

/-!
# Lemma 16.2.3, part 2: the length derivatives along the diagonal

With `uDiag`, `vDiag`, `UDiag`, `VDiag`, `PhiDiag` of `Ch16_L1623Diag.lean`, fix
`θ ∈ [π/2, θ₂]` and `0 < L ≤ θ₂/2`, put `a = -cos θ`, `s = sin θ`, `k = a/s` and let `u_L`,
`v_L` be the derivatives of `u`, `v` at `L`.

* `lin_eqs`: differentiating the two moments along `d = L` gives
  `v_L I_v - u_L I_u/(2s) = (1 - V) sin L` and `v_L J_v - u_L J_u/(2s) = (1 - V) cos L + s u_L`,
  that is `∫ g sin x = (1 - V) sin L` and `∫ g cos x = (1 - V) cos L + s u_L` for the variation
  `g(x) = v_L e^{kx} - u_L E(x)/(2s)` of `Y(x)` at fixed `x`. These are the two equations behind
  (16.15).
* `hasDerivAt_UDiag`: `U_L = e^{-kL} u_L + (1 - aU)/s`.
* `hasDerivAt_VDiag`: `V_L = g∗ + (aV - (1 + U)/2)/s = g∗ - z(L)`, with `g∗ = g(L)`.
* `hasDerivAt_PhiDiag`: `λ Φ_L = (s cos Φ + a sin Φ) u_L - sin Φ v_L`, where
  `s λ = A sin Φ + B cos Φ` (the formula of Section 16.2.2, `sin(θ - Φ) = s cos Φ + a sin Φ`).
* `phase_facts`: `λ ≥ 2`, `B sin Φ ≤ A - 1/2 ≤ s λ sin Φ` and `s λ ≤ A + B`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1623

open Real Set Filter Topology intervalIntegral AngledSofa.Paper.L1622

theorem hasDerivAt_Yw (θ u v x : ℝ) :
    HasDerivAt (ObtuseFive.Yw θ u v)
      ((-(cos θ / sin θ) * ObtuseFive.gw θ u v x + (1 / 2 - tan (θ / 2) / (2 * sin θ) -
        ObtuseFive.fw θ u x / (2 * sin θ))) / sin θ) x :=
  (((ObtuseFive.hasDerivAt_gw θ u v x).sub_const _).div_const _).sub_const 1

theorem hasDerivAt_Ew {θ : ℝ} (hs : sin θ ≠ 0) (x : ℝ) : ∃ E', HasDerivAt (ObtuseFive.Ew θ) E' x := by
  have h : ObtuseFive.Ew θ = fun x => 2 * sin θ * (ObtuseFive.Yw θ 0 0 x - ObtuseFive.Yw θ 1 0 x) := by
    funext x
    rw [ObtuseFive.Yw_affine hs 1 0 x]
    field_simp
    ring
  rw [h]
  exact ⟨_, ((hasDerivAt_Yw θ 0 0 x).sub (hasDerivAt_Yw θ 1 0 x)).const_mul _⟩

section Deriv

variable {θ L uL vL : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
  (hu : HasDerivAt (uDiag θ) uL L) (hv : HasDerivAt (vDiag θ) vL L)
include hθ hL0 hL hu hv

/-- **The linearized moment equations along the diagonal.** -/
theorem lin_eqs :
    vL * ObtuseFive.Ivw θ L - uL / (2 * sin θ) * ObtuseFive.Iuw θ L =
        (1 - VDiag θ L) * sin L ∧
      vL * ObtuseFive.Jvw θ L - uL / (2 * sin θ) * ObtuseFive.Juw θ L =
        (1 - VDiag θ L) * cos L + sin θ * uL := by
  have hP := prm_at hθ hL0 hL
  have hs := hP.s_ne
  have hev := diag_eventually hθ hL0 hL
  -- the value of `Yw` at the end
  have hY : ObtuseFive.Yw θ (uDiag θ L) (vDiag θ L) L = VDiag θ L - 1 := by
    rw [VDiag_eq hP, ← gw_bridge hs L L L]
    simp [uDiag, vDiag]
  have hYa := ObtuseFive.Yw_affine hs (uDiag θ L) (vDiag θ L) L
  -- the sine moment
  have hG1 : HasDerivAt (fun y => I0 θ y + vDiag θ y * ObtuseFive.Ivw θ y -
      uDiag θ y / (2 * sin θ) * ObtuseFive.Iuw θ y)
      (ObtuseFive.Yw θ 0 0 L * sin L + (vL * ObtuseFive.Ivw θ L +
        vDiag θ L * (exp (-(cos θ / sin θ) * L) * sin L)) -
        (uL / (2 * sin θ) * ObtuseFive.Iuw θ L +
          uDiag θ L / (2 * sin θ) * (ObtuseFive.Ew θ L * sin L))) L :=
    ((hasDerivAt_I0 hs L).add (hv.mul (hasDerivAt_Ivw hs L))).sub
      ((hu.div_const _).mul (hasDerivAt_Iuw hs L))
  have hz1 : (fun y => I0 θ y + vDiag θ y * ObtuseFive.Ivw θ y -
      uDiag θ y / (2 * sin θ) * ObtuseFive.Iuw θ y) =ᶠ[𝓝 L] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    have := (mom_diag hy.1).1
    rw [ObtuseFive.MIw_affine hs] at this
    exact this
  have e1 := hG1.unique ((hasDerivAt_const L (0 : ℝ)).congr_of_eventuallyEq hz1)
  -- the cosine moment
  have hG2 : HasDerivAt (fun y => R0 θ y + vDiag θ y * ObtuseFive.Jvw θ y -
      uDiag θ y / (2 * sin θ) * ObtuseFive.Juw θ y - sin θ * uDiag θ y)
      (ObtuseFive.Yw θ 0 0 L * cos L + (vL * ObtuseFive.Jvw θ L +
        vDiag θ L * (exp (-(cos θ / sin θ) * L) * cos L)) -
        (uL / (2 * sin θ) * ObtuseFive.Juw θ L +
          uDiag θ L / (2 * sin θ) * (ObtuseFive.Ew θ L * cos L)) - sin θ * uL) L :=
    (((hasDerivAt_R0 hs L).add (hv.mul (hasDerivAt_Jvw hs L))).sub
      ((hu.div_const _).mul (hasDerivAt_Juw hs L))).sub (hu.const_mul _)
  have hz2 : (fun y => R0 θ y + vDiag θ y * ObtuseFive.Jvw θ y -
      uDiag θ y / (2 * sin θ) * ObtuseFive.Juw θ y - sin θ * uDiag θ y) =ᶠ[𝓝 L]
      fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    have := (mom_diag hy.1).2
    rw [ObtuseFive.MRw_affine hs] at this
    exact this
  have e2 := hG2.unique ((hasDerivAt_const L (0 : ℝ)).congr_of_eventuallyEq hz2)
  constructor
  · linear_combination e1 + sin L * hYa - sin L * hY
  · linear_combination e2 + cos L * hYa - cos L * hY

/-- **`U_L = e^{-kL} u_L + (1 - aU)/s`.** -/
theorem hasDerivAt_UDiag :
    HasDerivAt (UDiag θ)
      (uL * exp (-(-cos θ / sin θ) * L) + (1 - -cos θ * UDiag θ L) / sin θ) L := by
  have hP := prm_at hθ hL0 hL
  have hs := hP.s_ne
  have h1 : HasDerivAt (fun x => exp (-(-cos θ / sin θ) * x))
      (exp (-(-cos θ / sin θ) * L) * (-(-cos θ / sin θ) * 1)) L :=
    ((hasDerivAt_id L).const_mul _).exp
  have h := (hu.mul h1).add (hasDerivAt_X0 (a := -cos θ) hs L)
  have h' : HasDerivAt (UDiag θ) _ L :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun y => (rfl :
      UDiag θ y = uDiag θ y * exp (-(-cos θ / sin θ) * y) + X0 (-cos θ) (sin θ) y))
  refine h'.congr_deriv ?_
  have : UDiag θ L = uDiag θ L * exp (-(-cos θ / sin θ) * L) + X0 (-cos θ) (sin θ) L := rfl
  rw [this]
  field_simp
  ring

/-- **`V_L = g∗ + (aV - (1 + U)/2)/s`**, with `g∗ = v_L e^{kL} - u_L E(L)/(2s)`. -/
theorem hasDerivAt_VDiag :
    HasDerivAt (VDiag θ)
      ((vL * exp (-(cos θ / sin θ) * L) - uL * ObtuseFive.Ew θ L / (2 * sin θ)) +
        (-cos θ * VDiag θ L - (1 + UDiag θ L) / 2) / sin θ) L := by
  have hP := prm_at hθ hL0 hL
  have hs := hP.s_ne
  have hev := diag_eventually hθ hL0 hL
  obtain ⟨E', hE'⟩ := hasDerivAt_Ew hs L
  have h1 : HasDerivAt (fun x => exp (-(cos θ / sin θ) * x))
      (exp (-(cos θ / sin θ) * L) * (-(cos θ / sin θ) * 1)) L :=
    ((hasDerivAt_id L).const_mul _).exp
  have hY1 := hasDerivAt_Y1 (a := -cos θ) (L := L) (d := L) hs L
  have h := (hY1.add ((hv.sub_const (vDiag θ L)).mul h1)).sub
    (((hu.sub_const (uDiag θ L)).div_const (2 * sin θ)).mul hE')
  have hfun : VDiag θ =ᶠ[𝓝 L] fun y => L1622.Y1 (-cos θ) (sin θ) L L y +
      (vDiag θ y - vDiag θ L) * exp (-(cos θ / sin θ) * y) -
      (uDiag θ y - uDiag θ L) / (2 * sin θ) * ObtuseFive.Ew θ y := by
    filter_upwards [hev] with y hy
    rw [VDiag_eq hy.1, ← gw_bridge hs y y y, ← gw_bridge hs L L y,
      ObtuseFive.Yw_affine hs (uSol (-cos θ) (sin θ) y y),
      ObtuseFive.Yw_affine hs (uSol (-cos θ) (sin θ) L L)]
    simp only [uDiag, vDiag]
    ring
  refine (h.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hV : VDiag θ L = L1622.Y1 (-cos θ) (sin θ) L L L := VDiag_eq hP
  have hU : UDiag θ L = Xs (-cos θ) (sin θ) L L L := rfl
  rw [hV, hU]
  ring

end Deriv

/-! ## The phase angle -/

/-- Implicit differentiation of the phase equation (16.4). -/
theorem phase_deriv {A B : ℝ → ℝ} {A' B' L : ℝ} (hA : HasDerivAt A A' L) (hB : HasDerivAt B B' L)
    (hev : ∀ᶠ y in 𝓝 L, 1 / 2 < A y ∧ 0 < B y) :
    ∃ Φ', HasDerivAt (fun y => phiOf (A y) (B y)) Φ' L ∧
      (A L * sin (phiOf (A L) (B L)) + B L * cos (phiOf (A L) (B L))) * Φ' =
        A' * cos (phiOf (A L) (B L)) - B' * sin (phiOf (A L) (B L)) := by
  have h0 := hev.self_of_nhds
  set ψ : ℝ → ℝ := fun y => phiOf (A y) (B y) with hψ
  have hd : DifferentiableAt ℝ ψ L :=
    differentiableAt_phiOf hA.differentiableAt hB.differentiableAt h0.1.le h0.2
  have hψd : HasDerivAt ψ (deriv ψ L) L := hd.hasDerivAt
  refine ⟨deriv ψ L, hψd, ?_⟩
  have hG := (hA.mul ((hasDerivAt_cos (ψ L)).comp L hψd)).sub
    (hB.mul ((hasDerivAt_sin (ψ L)).comp L hψd))
  have hc : (fun y => A y * cos (ψ y) - B y * sin (ψ y)) =ᶠ[𝓝 L] fun _ => (1 / 2 : ℝ) := by
    filter_upwards [hev] with y hy
    exact (phiOf_spec hy.1.le hy.2).2
  have := hG.unique ((hasDerivAt_const L (1 / 2 : ℝ)).congr_of_eventuallyEq hc)
  simp only [Function.comp_apply] at this
  linear_combination -this

/-- **Facts about the phase vector** (Section 16.1.3): with `s λ = A sin Φ + B cos Φ`,
`λ ≥ 2`, `B sin Φ ≤ A - 1/2 ≤ s λ sin Φ` and `s λ ≤ A + B`. -/
theorem phase_facts {A B s Φ : ℝ} (hs : 0 < s) (hA : 1 / 2 ≤ A) (hB : 2 * s ≤ B)
    (hΦ : Φ ∈ Ico 0 (π / 2)) (he : A * cos Φ - B * sin Φ = 1 / 2) :
    2 ≤ (A * sin Φ + B * cos Φ) / s ∧ B * sin Φ ≤ A - 1 / 2 ∧
      A - 1 / 2 ≤ (A * sin Φ + B * cos Φ) * sin Φ ∧ A * sin Φ + B * cos Φ ≤ A + B := by
  have hsin0 : 0 ≤ sin Φ := sin_nonneg_of_nonneg_of_le_pi hΦ.1 (by linarith [pi_pos, hΦ.2])
  have hcos0 : 0 ≤ cos Φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hΦ.1], hΦ.2.le⟩
  have hsc := sin_sq_add_cos_sq Φ
  have hs1 := sin_le_one Φ
  have hc1 := cos_le_one Φ
  have hid : (A * sin Φ + B * cos Φ - B) * sin Φ = (1 - cos Φ) * (A + 1 / 2) := by
    linear_combination (-(cos Φ) + 1) * he + A * hsc
  have hslam : B ≤ A * sin Φ + B * cos Φ := by
    rcases eq_or_lt_of_le hsin0 with h0 | h0
    · have hΦ0 : Φ = 0 := by
        have := sin_eq_zero_iff_of_lt_of_lt (x := Φ) (by linarith [pi_pos, hΦ.1])
          (by linarith [pi_pos, hΦ.2])
        exact this.mp h0.symm
      rw [hΦ0, sin_zero, cos_zero]; linarith
    · have h1 : 0 ≤ (1 - cos Φ) * (A + 1 / 2) := mul_nonneg (by linarith) (by linarith)
      rw [← hid] at h1
      have := nonneg_of_mul_nonneg_left h1 h0
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hs]; linarith
  · nlinarith
  · have e : (A * sin Φ + B * cos Φ) * sin Φ = A - cos Φ / 2 := by
      linear_combination -cos Φ * he + A * hsc
    rw [e]; linarith
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : 0 ≤ 1 - sin Φ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : 0 ≤ 1 - cos Φ)]

section Phase

variable {θ L uL vL : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
  (hu : HasDerivAt (uDiag θ) uL L) (hv : HasDerivAt (vDiag θ) vL L)
include hθ hL0 hL hu hv

/-- **The length derivative of the phase angle**: `λ Φ_L = (s cos Φ + a sin Φ) u_L - sin Φ v_L`
with `s λ = A sin Φ + B cos Φ`. -/
theorem hasDerivAt_PhiDiag :
    ∃ ΦL, HasDerivAt (PhiDiag θ) ΦL L ∧
      (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
          Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ * ΦL =
        (sin θ * cos (PhiDiag θ L) + -cos θ * sin (PhiDiag θ L)) * uL -
          sin (PhiDiag θ L) * vL := by
  have hP := prm_at hθ hL0 hL
  have hs := hP.s_ne
  have hA : HasDerivAt (fun y => Aph (-cos θ) (sin θ) y y) (sin θ * (sin θ * uL)) L :=
    ((hu.const_mul (sin θ)).const_mul (sin θ)).const_add _
  have hB : HasDerivAt (fun y => Bph (-cos θ) (sin θ) y y)
      (sin θ * vL - -cos θ * (sin θ * uL)) L :=
    (((hv.const_add 1).const_mul (sin θ)).sub ((hu.const_mul (sin θ)).const_mul (-cos θ))).congr_deriv
      (by ring)
  have hev : ∀ᶠ y in 𝓝 L, 1 / 2 < Aph (-cos θ) (sin θ) y y ∧ 0 < Bph (-cos θ) (sin θ) y y := by
    filter_upwards [diag_eventually hθ hL0 hL] with y hy
    have hy0 : y ∈ Icc 0 y := ⟨hy.1.L_pos.le, le_rfl⟩
    exact ⟨hy.1.Aph_gt hy0, by linarith [hy.1.Bph_ge hy0, hy.1.s_pos]⟩
  obtain ⟨Φ', hΦ', he⟩ := phase_deriv hA hB hev
  refine ⟨Φ', hΦ', ?_⟩
  have e : PhiDiag θ L = phiOf (Aph (-cos θ) (sin θ) L L) (Bph (-cos θ) (sin θ) L L) := rfl
  rw [e, div_mul_eq_mul_div, div_eq_iff hs, he]
  ring

end Phase

end AngledSofa.Paper.L1623
