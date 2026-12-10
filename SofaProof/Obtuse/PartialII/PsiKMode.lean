import SofaProof.Obtuse.PartialII.Thm1852
import SofaProof.Obtuse.PartialII.EndRadius
import SofaProof.Obtuse.PartialII.PsiKAlg

/-!
# Theorem 17.7.3 for a partial turn: the two-mode stationary curve

Section 17.7, "The stationary curve with prescribed endpoints". The wall components
`f_e, g_e` (`fK`, `gK`) solve `s f' = −c f − 2g`, `s g' = 2f + c g` with phase `ν (t − ϰ/2)` and
amplitudes `P` (odd mode) and `P₂` (even mode); the momentum is `p = f_e e₁ − g_e e₂` and the
curve `y_e = (x₀, 0) + R⁻¹ (p − p(0)) / 3` (`YK1`, `YK2`).

* `YK_end`: with `2 D₁ P = 3 d₋ cos t*`, `2 D₂ P₂ = −3 d₊ sin t*` the curve ends at `−x₁ v₁(ϰ)`.
* `D1K_pos`, `D2K_pos`, `N1K_pos`, `N2K_pos`: Lemma 17.7.2 (signs of the endpoint coefficients);
  `N₁ = s ϱ_A(0) · χ N₂` (`N1K_eq`) and `s ϱ_A(0) > tan(ε/2)` (Lemma 18.6.2) give `N₁ > 0`.
* `psiK_YK`: the value (17.19) of `Ψ_ϰ(y_e)`; `psiK_YK_nonpos`: `Ψ_ϰ(y_e) ≤ 0`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace PartialQ

open Concavity

/-- The phase `ν (t − ϰ/2)` of the stationary curve of a partial turn, `ϰ = γ − ε`. -/
def phK (θ ε t : ℝ) : ℝ := Teardrop.ν θ * (t - (π - θ - ε) / 2)

/-- The first wall component `f_e` of the two-mode stationary curve (Section 17.7):
`(f_e − g_e)/2 = P cos νσ − P₂ sin νσ`, `χ (f_e + g_e)/2 = P sin νσ + P₂ cos νσ`, `σ = t − ϰ/2`. -/
def fK (θ ε P P2 t : ℝ) : ℝ :=
  P * (cos (phK θ ε t) + sin (phK θ ε t) / Teardrop.χ θ) +
    P2 * (-sin (phK θ ε t) + cos (phK θ ε t) / Teardrop.χ θ)

/-- The second wall component `g_e` of the two-mode stationary curve. -/
def gK (θ ε P P2 t : ℝ) : ℝ :=
  P * (-cos (phK θ ε t) + sin (phK θ ε t) / Teardrop.χ θ) +
    P2 * (sin (phK θ ε t) + cos (phK θ ε t) / Teardrop.χ θ)

variable {θ ε : ℝ}

theorem hasDerivAt_phK (t : ℝ) : HasDerivAt (phK θ ε) (Teardrop.ν θ) t := by
  unfold phK
  simpa using ((hasDerivAt_id t).sub_const ((π - θ - ε) / 2)).const_mul (Teardrop.ν θ)

theorem hasDerivAt_fK (h : Teardrop.Angle θ) (P P2 t : ℝ) :
    HasDerivAt (fK θ ε P P2) ((-cos θ * fK θ ε P P2 t - 2 * gK θ ε P P2 t) / sin θ) t := by
  have hχ := h.χ_pos.ne'
  have hs := h.sin_ne
  have hd := hasDerivAt_phK (θ := θ) (ε := ε) t
  have h1 := ((hd.cos.add (hd.sin.div_const (Teardrop.χ θ))).const_mul P).add
    ((hd.sin.neg.add (hd.cos.div_const (Teardrop.χ θ))).const_mul P2)
  refine h1.congr_deriv ?_
  have hA := nu_chi h
  have hB := nu_sin h
  simp only [fK, gK]
  field_simp
  linear_combination P * ((-sin (phK θ ε t)) * hA + cos (phK θ ε t) * hB) +
    P2 * ((-cos (phK θ ε t)) * hA - sin (phK θ ε t) * hB)

theorem hasDerivAt_gK (h : Teardrop.Angle θ) (P P2 t : ℝ) :
    HasDerivAt (gK θ ε P P2) ((2 * fK θ ε P P2 t + cos θ * gK θ ε P P2 t) / sin θ) t := by
  have hχ := h.χ_pos.ne'
  have hs := h.sin_ne
  have hd := hasDerivAt_phK (θ := θ) (ε := ε) t
  have h1 := ((hd.cos.neg.add (hd.sin.div_const (Teardrop.χ θ))).const_mul P).add
    ((hd.sin.add (hd.cos.div_const (Teardrop.χ θ))).const_mul P2)
  refine h1.congr_deriv ?_
  have hA := nu_chi h
  have hB := nu_sin h
  simp only [fK, gK]
  field_simp
  linear_combination P * (sin (phK θ ε t) * hA + cos (phK θ ε t) * hB) +
    P2 * (cos (phK θ ε t) * hA - sin (phK θ ε t) * hB)

/-- The momentum `p = f_e e₁ − g_e e₂`. -/
def pK1 (θ ε P P2 t : ℝ) : ℝ := fK θ ε P P2 t * sin (θ + t) - gK θ ε P P2 t * sin t

def pK2 (θ ε P P2 t : ℝ) : ℝ := -fK θ ε P P2 t * cos (θ + t) + gK θ ε P P2 t * cos t

/-- The velocity `y_e' = (g_e v₁ + f_e v₂)/s`. -/
def vK1 (θ ε P P2 t : ℝ) : ℝ := (gK θ ε P P2 t * cos (θ + t) + fK θ ε P P2 t * cos t) / sin θ

def vK2 (θ ε P P2 t : ℝ) : ℝ := (gK θ ε P P2 t * sin (θ + t) + fK θ ε P P2 t * sin t) / sin θ

/-- The stationary curve `y_e = (x₀, 0) + R⁻¹ (p − p(0)) / 3` from `(x₀, 0)`
(`p − 3 R y_e` is constant). -/
def YK1 (θ ε P P2 x0 t : ℝ) : ℝ := x0 + (pK2 θ ε P P2 t - pK2 θ ε P P2 0) / 3

def YK2 (θ ε P P2 t : ℝ) : ℝ := -(pK1 θ ε P P2 t - pK1 θ ε P P2 0) / 3

section Deriv

variable (h : Teardrop.Angle θ) (P P2 : ℝ)
include h

theorem hasDerivAt_pK2 (t : ℝ) : HasDerivAt (pK2 θ ε P P2) (3 * vK1 θ ε P P2 t) t := by
  have hs := h.sin_ne
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := ((hasDerivAt_fK (ε := ε) h P P2 t).mul hθt.cos).neg.add
    ((hasDerivAt_gK (ε := ε) h P P2 t).mul (hasDerivAt_cos t))
  have e : pK2 θ ε P P2 = fun x => -(fK θ ε P P2 x * cos (θ + x)) + gK θ ε P P2 x * cos x := by
    funext x; simp only [pK2]; ring
  rw [e]
  refine h1.congr_deriv ?_
  simp only [vK1]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fK θ ε P P2 t * cos t) * sin_sq_add_cos_sq θ

theorem hasDerivAt_pK1 (t : ℝ) : HasDerivAt (pK1 θ ε P P2) (-(3 * vK2 θ ε P P2 t)) t := by
  have hs := h.sin_ne
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := ((hasDerivAt_fK (ε := ε) h P P2 t).mul hθt.sin).sub
    ((hasDerivAt_gK (ε := ε) h P P2 t).mul (hasDerivAt_sin t))
  refine h1.congr_deriv ?_
  simp only [vK2]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(fK θ ε P P2 t * sin t)) * sin_sq_add_cos_sq θ

theorem hasDerivAt_YK1 (x0 t : ℝ) : HasDerivAt (YK1 θ ε P P2 x0) (vK1 θ ε P P2 t) t := by
  have := (((hasDerivAt_pK2 (ε := ε) h P P2 t).sub_const (pK2 θ ε P P2 0)).div_const 3).const_add x0
  refine this.congr_deriv ?_
  ring

theorem hasDerivAt_YK2 (t : ℝ) : HasDerivAt (YK2 θ ε P P2) (vK2 θ ε P P2 t) t := by
  have := (((hasDerivAt_pK1 (ε := ε) h P P2 t).sub_const (pK1 θ ε P P2 0)).neg).div_const 3
  have e : YK2 θ ε P P2 = fun x => -(pK1 θ ε P P2 x - pK1 θ ε P P2 0) / 3 := rfl
  rw [e]
  refine this.congr_deriv ?_
  ring

theorem continuous_fK : Continuous (fK θ ε P P2) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fK h P P2 t).continuousAt

theorem continuous_gK : Continuous (gK θ ε P P2) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_gK h P P2 t).continuousAt

theorem continuous_vK1 : Continuous (vK1 θ ε P P2) := by
  have := continuous_fK (ε := ε) h P P2; have := continuous_gK (ε := ε) h P P2
  unfold vK1; fun_prop

theorem continuous_vK2 : Continuous (vK2 θ ε P P2) := by
  have := continuous_fK (ε := ε) h P P2; have := continuous_gK (ε := ε) h P P2
  unfold vK2; fun_prop

theorem continuous_pK1 : Continuous (pK1 θ ε P P2) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pK1 h P P2 t).continuousAt

theorem continuous_pK2 : Continuous (pK2 θ ε P P2) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pK2 h P P2 t).continuousAt

theorem continuous_YK1 (x0 : ℝ) : Continuous (YK1 θ ε P P2 x0) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_YK1 h P P2 x0 t).continuousAt

theorem continuous_YK2 : Continuous (YK2 θ ε P P2) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_YK2 h P P2 t).continuousAt

theorem deriv_YK1 (x0 : ℝ) : deriv (YK1 θ ε P P2 x0) = vK1 θ ε P P2 :=
  funext fun t => (hasDerivAt_YK1 h P P2 x0 t).deriv

theorem deriv_YK2 : deriv (YK2 θ ε P P2) = vK2 θ ε P P2 :=
  funext fun t => (hasDerivAt_YK2 h P P2 t).deriv

theorem contDiff_YK1 (x0 : ℝ) : ContDiff ℝ 1 (YK1 θ ε P P2 x0) := by
  rw [contDiff_one_iff_deriv, deriv_YK1 h]
  exact ⟨fun t => (hasDerivAt_YK1 h P P2 x0 t).differentiableAt, continuous_vK1 h P P2⟩

theorem contDiff_YK2 : ContDiff ℝ 1 (YK2 θ ε P P2) := by
  rw [contDiff_one_iff_deriv, deriv_YK2 h]
  exact ⟨fun t => (hasDerivAt_YK2 h P P2 t).differentiableAt, continuous_vK2 h P P2⟩

theorem contDiff_pK1 : ContDiff ℝ 1 (pK1 θ ε P P2) := by
  rw [contDiff_one_iff_deriv, show deriv (pK1 θ ε P P2) = fun t => -(3 * vK2 θ ε P P2 t) from
    funext fun t => (hasDerivAt_pK1 h P P2 t).deriv]
  exact ⟨fun t => (hasDerivAt_pK1 h P P2 t).differentiableAt,
    by have := continuous_vK2 (ε := ε) h P P2; fun_prop⟩

theorem contDiff_pK2 : ContDiff ℝ 1 (pK2 θ ε P P2) := by
  rw [contDiff_one_iff_deriv, show deriv (pK2 θ ε P P2) = fun t => 3 * vK1 θ ε P P2 t from
    funext fun t => (hasDerivAt_pK2 h P P2 t).deriv]
  exact ⟨fun t => (hasDerivAt_pK2 h P P2 t).differentiableAt,
    by have := continuous_vK1 (ε := ε) h P P2; fun_prop⟩

/-- `e₁ · y_e' = f_e`. -/
theorem e1_vK (t : ℝ) :
    vK1 θ ε P P2 t * sin (θ + t) - vK2 θ ε P P2 t * cos (θ + t) = fK θ ε P P2 t := by
  have hs := h.sin_ne
  simp only [vK1, vK2]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fK θ ε P P2 t * sin θ) * sin_sq_add_cos_sq t

/-- `e₂ · y_e' = −g_e`. -/
theorem e2_vK (t : ℝ) :
    vK1 θ ε P P2 t * sin t - vK2 θ ε P P2 t * cos t = -gK θ ε P P2 t := by
  have hs := h.sin_ne
  simp only [vK1, vK2]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(gK θ ε P P2 t * sin θ)) * sin_sq_add_cos_sq t

/-- `y_e' · p = f_e² + g_e²`. -/
theorem vK_p (t : ℝ) :
    vK1 θ ε P P2 t * pK1 θ ε P P2 t + vK2 θ ε P P2 t * pK2 θ ε P P2 t =
      fK θ ε P P2 t ^ 2 + gK θ ε P P2 t ^ 2 := by
  have hs := h.sin_ne
  simp only [vK1, vK2, pK1, pK2]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fK θ ε P P2 t ^ 2 * sin θ + gK θ ε P P2 t ^ 2 * sin θ) * sin_sq_add_cos_sq t

end Deriv

/-! ## Endpoint values and the amplitudes -/

/-- `F₊ = cos X_ϰ + sin X_ϰ / χ` (Section 17.7). -/
def FpK (θ ε : ℝ) : ℝ := cos (XkII θ ε) + sin (XkII θ ε) / Teardrop.χ θ

/-- `G₊ = −cos X_ϰ + sin X_ϰ / χ`. -/
def GpK (θ ε : ℝ) : ℝ := -cos (XkII θ ε) + sin (XkII θ ε) / Teardrop.χ θ

/-- `H₊ = cos X_ϰ / χ + sin X_ϰ`. -/
def HpK (θ ε : ℝ) : ℝ := cos (XkII θ ε) / Teardrop.χ θ + sin (XkII θ ε)

/-- `H₋ = cos X_ϰ / χ − sin X_ϰ`. -/
def HmK (θ ε : ℝ) : ℝ := cos (XkII θ ε) / Teardrop.χ θ - sin (XkII θ ε)

/-- `D₁ = F₊ cos t* + G₊ cos γ̄` of (17.18), `t* = ε/2`. -/
def D1K (θ ε : ℝ) : ℝ := FpK θ ε * cos (ε / 2) + GpK θ ε * cos (gbarII θ ε)

/-- `D₂ = H₊ sin γ̄ − H₋ sin t*` of (17.18). -/
def D2K (θ ε : ℝ) : ℝ := HpK θ ε * sin (gbarII θ ε) - HmK θ ε * sin (ε / 2)

/-- `N₁ = D₁ − 3 G₊ cos γ̄` of (17.18). -/
def N1K (θ ε : ℝ) : ℝ := D1K θ ε - 3 * GpK θ ε * cos (gbarII θ ε)

/-- `N₂ = 3 H₊ sin γ̄ − D₂` of (17.18). -/
def N2K (θ ε : ℝ) : ℝ := 3 * HpK θ ε * sin (gbarII θ ε) - D2K θ ε

/-- The odd amplitude, `2 D₁ P = 3 d₋ cos t*`. -/
def PK (θ ε x0 x1 : ℝ) : ℝ := 3 * (x1 - x0) * cos (ε / 2) * (D1K θ ε)⁻¹ / 2

/-- The even amplitude, `2 D₂ P₂ = −3 d₊ sin t*`. -/
def P2K (θ ε x0 x1 : ℝ) : ℝ := -(3 * (x1 + x0) * sin (ε / 2) * (D2K θ ε)⁻¹) / 2

theorem phK_zero : phK θ ε 0 = -XkII θ ε := by unfold phK XkII; ring

theorem phK_kappa : phK θ ε (π - θ - ε) = XkII θ ε := by unfold phK XkII; ring

theorem fK_kappa (P P2 : ℝ) :
    fK θ ε P P2 (π - θ - ε) = P * FpK θ ε + P2 * HmK θ ε := by
  simp only [fK, phK_kappa, FpK, HmK]; ring

theorem gK_kappa (P P2 : ℝ) :
    gK θ ε P P2 (π - θ - ε) = P * GpK θ ε + P2 * HpK θ ε := by
  simp only [gK, phK_kappa, GpK, HpK]; ring

theorem fK_zero (P P2 : ℝ) : fK θ ε P P2 0 = -P * GpK θ ε + P2 * HpK θ ε := by
  simp only [fK, phK_zero, GpK, HpK, cos_neg, sin_neg]; ring

theorem gK_zero (P P2 : ℝ) : gK θ ε P P2 0 = -P * FpK θ ε + P2 * HmK θ ε := by
  simp only [gK, phK_zero, FpK, HmK, cos_neg, sin_neg]; ring

theorem cos_eps_half (ε : ℝ) : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
  have := cos_two_mul (ε / 2)
  rw [show 2 * (ε / 2) = ε by ring] at this
  rw [this]
  linear_combination sin_sq_add_cos_sq (ε / 2)

theorem sin_eps_half (ε : ℝ) : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
  have := sin_two_mul (ε / 2)
  rwa [show 2 * (ε / 2) = ε by ring] at this

theorem sin_kappa : sin (π - θ - ε) = sin θ * cos ε + cos θ * sin ε := by
  rw [show π - θ - ε = π - (θ + ε) by ring, sin_pi_sub, sin_add]

theorem cos_kappa : cos (π - θ - ε) = -cos θ * cos ε + sin θ * sin ε := by
  rw [show π - θ - ε = π - (θ + ε) by ring, cos_pi_sub, cos_add]; ring

section Signs

variable (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
include h0 h1 hε0 hε1

omit h1 in
theorem cos_half_pos' : 0 < cos (ε / 2) := by
  have := pi_pos; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

omit h1 in
theorem sin_half_pos : 0 < sin (ε / 2) := by
  have := pi_pos; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

omit h1 in
theorem cos_gbar_pos : 0 < cos (gbarII θ ε) := by
  have := pi_pos; unfold gbarII; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

omit h1 in
theorem sin_gbar_pos' : 0 < sin (gbarII θ ε) := by
  have := pi_pos; unfold gbarII; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

omit h1 in
theorem cos_gbar_le : cos (gbarII θ ε) ≤ cos (ε / 2) := by
  have := pi_pos; unfold gbarII
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

omit h1 in
theorem sin_half_le : sin (ε / 2) ≤ sin (gbarII θ ε) := by
  have := pi_pos; unfold gbarII
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `D₁ > 0` (Lemma 17.7.2, "Signs of the endpoint coefficients"). -/
theorem D1K_pos : 0 < D1K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0.le hε1
  have hcX : 0 ≤ cos (XkII θ ε) := cos_nonneg_of_mem_Icc ⟨by linarith, hX1⟩
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith [pi_pos])
  have hχ := h.χ_pos
  have e : D1K θ ε = cos (XkII θ ε) * (cos (ε / 2) - cos (gbarII θ ε)) +
      sin (XkII θ ε) / Teardrop.χ θ * (cos (ε / 2) + cos (gbarII θ ε)) := by
    unfold D1K FpK GpK; ring
  have a1 := mul_nonneg hcX (sub_nonneg.2 (cos_gbar_le h0 hε0 hε1))
  have b1 := cos_half_pos' h0 hε0 hε1
  have b2 := cos_gbar_pos h0 hε0 hε1
  have a2 : 0 < sin (XkII θ ε) / Teardrop.χ θ * (cos (ε / 2) + cos (gbarII θ ε)) :=
    mul_pos (div_pos hsX hχ) (by linarith)
  rw [e]; linarith

/-- `D₂ > 0` (Lemma 17.7.2). -/
theorem D2K_pos : 0 < D2K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0.le hε1
  have hcX : 0 ≤ cos (XkII θ ε) := cos_nonneg_of_mem_Icc ⟨by linarith, hX1⟩
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith [pi_pos])
  have hχ := h.χ_pos
  have e : D2K θ ε = cos (XkII θ ε) / Teardrop.χ θ * (sin (gbarII θ ε) - sin (ε / 2)) +
      sin (XkII θ ε) * (sin (gbarII θ ε) + sin (ε / 2)) := by
    unfold D2K HpK HmK; ring
  have a1 := mul_nonneg (div_nonneg hcX hχ.le) (sub_nonneg.2 (sin_half_le h0 hε0 hε1))
  have b1 := sin_half_pos h0 hε0 hε1
  have b2 := sin_gbar_pos' h0 hε0 hε1
  have a2 : 0 < sin (XkII θ ε) * (sin (gbarII θ ε) + sin (ε / 2)) :=
    mul_pos hsX (by linarith)
  rw [e]; linarith

/-- `N₁ = s ϱ_A(0) · χ N₂`: the ratio `N₁ / (χ N₂)` is the projected end radius
(Remark 17.7.4(i), Lemma 18.6.2). -/
theorem N1K_eq : N1K θ ε = sin θ * rhoA0II θ ε * chiN2II θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hχ := h.χ_pos.ne'
  have hN := (chiN2II_pos h0 h1 hε0.le hε1).ne'
  have hs := h.sin_ne
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hsc : cos θ ^ 2 + sin θ ^ 2 = 1 := by linear_combination sin_sq_add_cos_sq θ
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  exact (alg_N1 (rA := rhoA0II θ ε) (r0 := 1 / (2 + cos θ)) (m := mII θ ε)
    (Pm := PhiMinusII θ ε) (Pp := PhiPlusII θ ε) (N := chiN2II θ ε) (D1 := D1K θ ε)
    (Fp := FpK θ ε) (Gp := GpK θ ε) (cg := cos (gbarII θ ε)) (sg := sin (gbarII θ ε))
    (iSN := (sin θ * chiN2II θ ε)⁻¹) (ich := (Teardrop.χ θ)⁻¹) (chi := Teardrop.χ θ)
    (cX := cos (XkII θ ε)) (sX := sin (XkII θ ε)) (s := sin θ) (c := cos θ)
    (ch := cos (ε / 2)) (sh := sin (ε / 2)) rfl (by rw [mII]; ring) rfl
    (by rw [FpK]; ring) (by rw [GpK]; ring) (by field_simp) (inv_mul_cancel₀ (mul_ne_zero hs hN))
    (inv_mul_cancel₀ hχ) rfl rfl rfl cos_gbarII sin_gbarII hsc hhc (chi_rel θ)).symm

omit hε0 hε1 in
/-- `χ N₂` is the number `chiN2II` of Section 18.5. -/
theorem N2K_eq : Teardrop.χ θ * N2K θ ε = chiN2II θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hχ := h.χ_pos.ne'
  unfold N2K D2K HpK HmK chiN2II PhiPlusII PhiMinusII
  field_simp
  ring

/-- `N₁ > 0` (Lemma 17.7.2), from the end radius `s ϱ_A(0) > tan(ε/2)` (Lemma 18.6.2). -/
theorem N1K_pos : 0 < N1K θ ε := by
  rw [N1K_eq h0 h1 hε0 hε1]
  have := endRadius_gt h0 h1 hε0.le hε1
  have ht : 0 < tan (ε / 2) := by
    rw [tan_eq_sin_div_cos]
    exact div_pos (sin_half_pos h0 hε0 hε1) (cos_half_pos' h0 hε0 hε1)
  exact mul_pos (by linarith) (chiN2II_pos h0 h1 hε0.le hε1)

/-- `N₂ > 0` (Lemma 17.7.2). -/
theorem N2K_pos : 0 < N2K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have := N2K_eq (ε := ε) h0 h1
  have hN := chiN2II_pos h0 h1 hε0.le hε1
  rw [← this] at hN
  exact pos_of_mul_pos_right hN h.χ_pos.le

/-- **The endpoint conditions**: the stationary curve with amplitudes `P, P₂` runs from
`(x₀, 0)` to `x₁ (cos ε, −sin ε) = −x₁ v₁(ϰ)`. -/
theorem YK_end (x0 x1 : ℝ) :
    YK1 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) x0 (π - θ - ε) = x1 * cos ε ∧
      YK2 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) (π - θ - ε) = -(x1 * sin ε) := by
  have hD1 := (D1K_pos h0 h1 hε0 hε1).ne'
  have hD2 := (D2K_pos h0 h1 hε0 hε1).ne'
  have hθκ : θ + (π - θ - ε) = π - ε := by ring
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  have hck : cos (π - θ - ε) = -cos θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      sin θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [cos_kappa, cos_eps_half ε, sin_eps_half ε]
  have hsk : sin (π - θ - ε) = sin θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      cos θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [sin_kappa, cos_eps_half ε, sin_eps_half ε]
  have hd1 : D1K θ ε = FpK θ ε * cos (ε / 2) + GpK θ ε * (-cos θ * cos (ε / 2) +
      sin θ * sin (ε / 2)) := by rw [D1K, cos_gbarII]
  have hd2 : D2K θ ε = HpK θ ε * (sin θ * cos (ε / 2) + cos θ * sin (ε / 2)) -
      HmK θ ε * sin (ε / 2) := by rw [D2K, sin_gbarII]
  constructor
  · simp only [YK1, pK2, hθκ, cos_pi_sub, add_zero, cos_zero, mul_one]
    exact alg_YK1 (fK_kappa _ _) (gK_kappa _ _) (fK_zero _ _) (gK_zero _ _) rfl rfl
      (cos_eps_half ε) hck (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2) hd1 hd2 hhc
  · simp only [YK2, pK1, hθκ, sin_pi_sub, add_zero, sin_zero, mul_zero, sub_zero]
    exact alg_YK2 (fK_kappa _ _) (gK_kappa _ _) (fK_zero _ _) rfl rfl
      (sin_eps_half ε) hsk (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2) hd1 hd2 hhc

end Signs

/-! ## The area of the stationary curve -/

/-- Integrating `(3/2) y × y' − ½ y' · E y' = −½ (y · p)'` along the stationary curve
(proof of Theorem 17.7.3): `Ψ_ϰ(y_e) = −½ [y_e · p]₀^ϰ − 𝒯(x₀, x₁)`. -/
theorem psiK_YK_eq (h : Teardrop.Angle θ) (P P2 x0 : ℝ) :
    PsiK θ ε (YK1 θ ε P P2 x0) (YK2 θ ε P P2) =
      (-(1 / 2) * (YK1 θ ε P P2 x0 (π - θ - ε) * pK1 θ ε P P2 (π - θ - ε) +
          YK2 θ ε P P2 (π - θ - ε) * pK2 θ ε P P2 (π - θ - ε)) -
        -(1 / 2) * (YK1 θ ε P P2 x0 0 * pK1 θ ε P P2 0 + YK2 θ ε P P2 0 * pK2 θ ε P P2 0)) -
      tipCost θ ε (YK1 θ ε P P2 x0 0)
        (YK1 θ ε P P2 x0 (π - θ - ε) * cos ε - YK2 θ ε P P2 (π - θ - ε) * sin ε) := by
  have cY1 := continuous_YK1 (ε := ε) h P P2 x0
  have cY2 := continuous_YK2 (ε := ε) h P P2
  have cv1 := continuous_vK1 (ε := ε) h P P2
  have cv2 := continuous_vK2 (ε := ε) h P P2
  set v1 := vK1 θ ε P P2 with hv1
  set v2 := vK2 θ ε P P2 with hv2
  set Y1 := YK1 θ ε P P2 x0 with hY1
  set Y2 := YK2 θ ε P P2 with hY2
  set G : ℝ → ℝ := fun t => -(1 / 2) * (Y1 t * pK1 θ ε P P2 t + Y2 t * pK2 θ ε P P2 t) with hG
  set g : ℝ → ℝ := fun t => (3 / 2) * (Y1 t * v2 t - Y2 t * v1 t) -
    (1 / 2) * ((v1 t * sin (θ + t) - v2 t * cos (θ + t)) ^ 2 + (v1 t * sin t - v2 t * cos t) ^ 2)
    with hg
  have hGd : ∀ t, HasDerivAt G (g t) t := fun t => by
    have h1 := (((hasDerivAt_YK1 (ε := ε) h P P2 x0 t).mul (hasDerivAt_pK1 (ε := ε) h P P2 t)).add
      ((hasDerivAt_YK2 (ε := ε) h P P2 t).mul (hasDerivAt_pK2 (ε := ε) h P P2 t))).const_mul (-(1 / 2))
    refine h1.congr_deriv ?_
    have a1 := e1_vK (ε := ε) h P P2 t
    have a2 := e2_vK (ε := ε) h P P2 t
    have a3 := vK_p (ε := ε) h P P2 t
    simp only [hg]
    rw [a1, a2]
    linear_combination (-(1 / 2)) * a3
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hint : ∫ t in (0 : ℝ)..(π - θ - ε), g t = G (π - θ - ε) - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hGd t) (hgc.intervalIntegrable _ _)
  rw [← hint]
  rw [PsiK, deriv_YK1 h, deriv_YK2 h, ← hv1, ← hv2]
  congr 1
  rw [hg, intervalIntegral.integral_sub
    (f := fun t => (3 / 2) * (Y1 t * v2 t - Y2 t * v1 t))
    (g := fun t => (1 / 2) * ((v1 t * sin (θ + t) - v2 t * cos (θ + t)) ^ 2 +
      (v1 t * sin t - v2 t * cos t) ^ 2))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **The area of the stationary curve** (Theorem 17.7.3, (17.19)):
`Ψ_ϰ(y_e) = −(s/4) [cos t* N₁ / (D₁ cos γ̄) d₋² + sin t* N₂ / (D₂ sin γ̄) d₊²]`. -/
theorem psiK_YK (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ) (x0 x1 : ℝ) :
    PsiK θ ε (YK1 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) x0) (YK2 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1)) =
      -(sin θ / 4) * (cos (ε / 2) * N1K θ ε * (D1K θ ε)⁻¹ * (cos (gbarII θ ε))⁻¹ * (x1 - x0) ^ 2 +
        sin (ε / 2) * N2K θ ε * (D2K θ ε)⁻¹ * (sin (gbarII θ ε))⁻¹ * (x1 + x0) ^ 2) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hD1 := (D1K_pos h0 h1 hε0 hε1).ne'
  have hD2 := (D2K_pos h0 h1 hε0 hε1).ne'
  have hcg := (cos_gbar_pos h0 hε0 hε1).ne'
  have hsg := (sin_gbar_pos' h0 hε0 hε1).ne'
  have hθκ : θ + (π - θ - ε) = π - ε := by ring
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  have hck : cos (π - θ - ε) = -cos θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      sin θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [cos_kappa, cos_eps_half ε, sin_eps_half ε]
  have hsk : sin (π - θ - ε) = sin θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      cos θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [sin_kappa, cos_eps_half ε, sin_eps_half ε]
  obtain ⟨e1, e2⟩ := YK_end h0 h1 hε0 hε1 x0 x1
  set P := PK θ ε x0 x1 with hP
  set P2 := P2K θ ε x0 x1 with hP2
  have e10 : YK1 θ ε P P2 x0 0 = x0 := by simp [YK1]
  have e20 : YK2 θ ε P P2 0 = 0 := by simp [YK2]
  have p1k : pK1 θ ε P P2 (π - θ - ε) =
      fK θ ε P P2 (π - θ - ε) * sin ε - gK θ ε P P2 (π - θ - ε) * sin (π - θ - ε) := by
    rw [pK1, hθκ, sin_pi_sub]
  have p2k : pK2 θ ε P P2 (π - θ - ε) =
      fK θ ε P P2 (π - θ - ε) * cos ε + gK θ ε P P2 (π - θ - ε) * cos (π - θ - ε) := by
    rw [pK2, hθκ, cos_pi_sub]; ring
  have p10 : pK1 θ ε P P2 0 = fK θ ε P P2 0 * sin θ := by simp [pK1]
  rw [psiK_YK_eq h, e1, e2, e10, e20, p1k, p2k, p10, tipCost, N1K, N2K]
  linear_combination alg_val (gK_kappa (θ := θ) (ε := ε) P P2) (fK_zero (θ := θ) (ε := ε) P P2)
    hP hP2 (cos_eps_half ε) (sin_eps_half ε) hsk hck (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2)
    (inv_mul_cancel₀ hcg) (inv_mul_cancel₀ hsg) hhc

/-- `Ψ_ϰ(y_e) ≤ 0`: both endpoint costs are nonnegative (Lemma 17.7.2). -/
theorem psiK_YK_nonpos (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    (x0 x1 : ℝ) :
    PsiK θ ε (YK1 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) x0)
      (YK2 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1)) ≤ 0 := by
  rw [psiK_YK h0 h1 hε0 hε1]
  have hs := (show Teardrop.Angle θ from ⟨h0.le, h1⟩).sin_pos
  have a1 := cos_half_pos' h0 hε0 hε1
  have a2 := sin_half_pos h0 hε0 hε1
  have a3 := cos_gbar_pos h0 hε0 hε1
  have a4 := sin_gbar_pos' h0 hε0 hε1
  have a5 := D1K_pos h0 h1 hε0 hε1
  have a6 := D2K_pos h0 h1 hε0 hε1
  have a7 := N1K_pos h0 h1 hε0 hε1
  have a8 := N2K_pos h0 h1 hε0 hε1
  have : 0 ≤ cos (ε / 2) * N1K θ ε * (D1K θ ε)⁻¹ * (cos (gbarII θ ε))⁻¹ * (x1 - x0) ^ 2 +
      sin (ε / 2) * N2K θ ε * (D2K θ ε)⁻¹ * (sin (gbarII θ ε))⁻¹ * (x1 + x0) ^ 2 := by
    positivity
  have : 0 < sin θ / 4 := by positivity
  nlinarith

end PartialQ
end AngledSofa.Obtuse
