import SofaProof.Paper.Ch16L1622Main
import SofaProof.ObtuseFive.PivotCrossing

/-!
# Lemma 16.2.3, part 1: the moment solution along the diagonal `d = L`

Lemma 16.2.3 varies the length `L` along the diagonal `d = L` of the phase triangle at a fixed
hallway angle `θ ∈ [π/2, θ₂]`. With `a = -cos θ` and `s = sin θ`, the moment solution at
prescribed lengths of Section 16.1 is `uSol a s L d`, `vSol a s L d` (`Ch16L1622Sol.lean`,
Lemma 16.1.1). On the diagonal we write

* `uDiag θ L = uSol a s L L` and `vDiag θ L = vSol a s L L` for the initial arm values `u, v`;
* `UDiag θ L = X(L)` and `VDiag θ L = V = Y(L)` for the final values of the two arms;
* `PhiDiag θ L = Φ`, the phase angle of (16.4) (`phiOf`, the unique solution in `[0, π/2)`).

On the diagonal the whole interval `[0, L]` has one contact pattern, so the arms do not depend on
`L`. In the coordinates `(L, u, v)` of `ObtuseFive/JacobianO.lean` the two moments are the smooth
functions `MIw θ`, `MRw θ`, affine in `(u, v)` with an invertible matrix (`momDet_pos`).

* `fw_bridge`, `gw_bridge`: the arms `fw`, `gw` of `JacobianO.lean` agree with the arms `Xu`, `Y1`
  of `Ch16L1622Sol.lean` (one linear ODE with one initial value).
* `mom_diag`: `(L, uDiag, vDiag)` is a zero of both moments.
* `cramer`, `diag_eventually`: Cramer's rule near every `L ∈ (0, θ₂/2]`, hence `uDiag`, `vDiag`
  are differentiable (`hasDerivAt_uDiag`, `hasDerivAt_vDiag`).

The linearized moment equations and the derivatives of `U`, `V`, `Φ` are in
`Ch16_L1623Lin.lean`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1623

open Real Set Filter Topology intervalIntegral AngledSofa.Paper.L1622

/-! ## Uniqueness for a scalar linear ODE -/

theorem ode_unique {c : ℝ} {f g F : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (c * f x + F x) x)
    (hg : ∀ x, HasDerivAt g (c * g x + F x) x) (h0 : f 0 = g 0) : f = g := by
  set D : ℝ → ℝ := fun x => exp (-c * x) * (f x - g x) with hD
  have hDd : ∀ x, HasDerivAt D 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (-c * x)) (exp (-c * x) * (-c * 1)) x :=
      ((hasDerivAt_id x).const_mul _).exp
    refine (h1.mul ((hf x).sub (hg x))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hc : ∀ x, D x = D 0 := fun x =>
    is_const_of_deriv_eq_zero (fun x => (hDd x).differentiableAt) (fun x => (hDd x).deriv) x 0
  funext x
  have h00 : D 0 = 0 := by simp [hD, h0]
  have := hc x
  rw [h00, hD] at this
  have := (mul_eq_zero.mp this).resolve_left (exp_pos _).ne'
  linarith

/-! ## The two descriptions of the arms agree -/

section Bridge

variable {θ : ℝ} (hs : sin θ ≠ 0)
include hs

theorem tau_rel : tan (θ / 2) * (1 + cos θ) = sin θ := AngledSofa.FiveSofa.tau_one_add hs

theorem fw_zero (u : ℝ) : ObtuseFive.fw θ u 0 = tan (θ / 2) + sin θ * u := by
  simp [ObtuseFive.fw, FivePhase.linODE_def]

theorem gw_zero (u v : ℝ) : ObtuseFive.gw θ u v 0 = tan (θ / 2) + sin θ * v := by
  simp [ObtuseFive.gw, FivePhase.linODE_def]

/-- **The first arm.** `(fw - τ)/s` is the arm `X` of Section 16.1 with `X(0) = u`. -/
theorem fw_bridge (u x : ℝ) :
    (ObtuseFive.fw θ u x - tan (θ / 2)) / sin θ = Xu (-cos θ) (sin θ) u x := by
  have hτ := tau_rel hs
  have h := ode_unique (c := cos θ / sin θ) (F := fun _ => 1 / sin θ)
    (f := fun x => (ObtuseFive.fw θ u x - tan (θ / 2)) / sin θ) (g := Xu (-cos θ) (sin θ) u)
    (fun x => by
      refine (((ObtuseFive.hasDerivAt_fw θ u x).sub_const _).div_const _).congr_deriv ?_
      field_simp
      linear_combination hτ)
    (fun x => (hasDerivAt_Xu hs u x).congr_deriv (by field_simp; ring))
    (by simp only [fw_zero hs, Xu_zero]; field_simp; ring)
  exact congrFun h x

/-- **The reflected arm.** `Yw + 1 = (gw - τ)/s` is the arm `Y₁` of Section 16.1 with the same
initial values. -/
theorem gw_bridge (L d x : ℝ) :
    ObtuseFive.Yw θ (uSol (-cos θ) (sin θ) L d) (vSol (-cos θ) (sin θ) L d) x + 1 =
      L1622.Y1 (-cos θ) (sin θ) L d x := by
  have hτ := tau_rel hs
  set u := uSol (-cos θ) (sin θ) L d
  set v := vSol (-cos θ) (sin θ) L d
  have h := ode_unique (c := -cos θ / sin θ)
    (F := fun x => -(1 + Xs (-cos θ) (sin θ) L d x) / (2 * sin θ))
    (f := fun x => ObtuseFive.Yw θ u v x + 1) (g := L1622.Y1 (-cos θ) (sin θ) L d)
    (fun x => by
      have hX := fw_bridge hs u x
      have e : Xs (-cos θ) (sin θ) L d x = Xu (-cos θ) (sin θ) u x := rfl
      refine ((((ObtuseFive.hasDerivAt_gw θ u v x).sub_const _).div_const _).sub_const 1
        |>.add_const 1).congr_deriv ?_
      simp only [ObtuseFive.Yw]
      rw [e, ← hX]
      field_simp
      linear_combination (-2) * hτ)
    (fun x => (hasDerivAt_Y1 hs x).congr_deriv (by field_simp; ring))
    (by simp only [ObtuseFive.Yw]; rw [gw_zero hs, Y1_zero]; field_simp; ring)
  exact congrFun h x

end Bridge

/-! ## The standing hypotheses near the diagonal -/

/-- On `[π/2, θ₂]`, `Prm` holds for every length `0 < L < θ*/2`, a neighborhood of `(0, θ₂/2]`. -/
theorem prm_near {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L < ThreePhaseMatch.θStar / 2) :
    Prm (-cos θ) (sin θ) L := by
  have hb := ThreePhaseMatch.θStar_bounds
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt ObtuseFive.θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hc : cos ThreePhaseMatch.θStar < cos (2 * L) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) hb.2.le (by linarith)
  rw [ThreePhaseMatch.cos_θStar] at hc
  exact
    { s_pos := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) hπ
      sa := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
      a_nonneg := neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos]))
      a_lt := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
      L_pos := hL0
      L_le := FiveSofa.Moments.le_of_cos_two_mul hL0 (by linarith) hc }

theorem lt_θStar_half {L : ℝ} (hL : L ≤ θ₂ / 2) : L < ThreePhaseMatch.θStar / 2 := by
  have := ThreePhaseMatch.θ₂_lt_θStar; linarith

/-- The trigonometric bounds of `momDet_pos` and `lin_bounds` on the closed range `[π/2, θ₂]`. -/
theorem trig_Icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    0 < sin θ ∧ 0 ≤ -(cos θ / sin θ) ∧ -(cos θ / sin θ) ≤ 3 / 8 ∧ 351 / 400 < sin θ ^ 2 := by
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt ObtuseFive.θ₂_lt_two_pi_div_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos])
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos])
  have hc1 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  have hs2 : 351 / 400 < sin θ ^ 2 := by nlinarith
  refine ⟨hs, ?_, ?_, hs2⟩
  · rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  · rw [neg_div', div_le_iff₀ hs]
    nlinarith

/-! ## The diagonal solution -/

/-- `u = uSol` at `d = L`. -/
def uDiag (θ L : ℝ) : ℝ := uSol (-cos θ) (sin θ) L L

/-- `v = vSol` at `d = L`. -/
def vDiag (θ L : ℝ) : ℝ := vSol (-cos θ) (sin θ) L L

/-- `U = X(L)`, the final value of the first arm at `d = L`. -/
def UDiag (θ L : ℝ) : ℝ := Xs (-cos θ) (sin θ) L L L

/-- `V = Y(L)`, the final value of the reflected arm at `d = L`. -/
def VDiag (θ L : ℝ) : ℝ := VSol (-cos θ) (sin θ) L L

/-- `Φ`, the phase angle of (16.4) at `d = L`. -/
def PhiDiag (θ L : ℝ) : ℝ :=
  phiOf (Aph (-cos θ) (sin θ) L L) (Bph (-cos θ) (sin θ) L L)

/-- The final value is `Y₁(L)`. -/
theorem VDiag_eq {θ L : ℝ} (hP : Prm (-cos θ) (sin θ) L) :
    VDiag θ L = L1622.Y1 (-cos θ) (sin θ) L L L := by
  have h := hP.final_eq (d := L) ⟨hP.L_pos.le, le_rfl⟩
  simp only [FiveSofa.Moments.pw, le_refl, if_true] at h
  exact h.symm

/-- **The diagonal solution is a zero of both moments.** -/
theorem mom_diag {θ L : ℝ} (hP : Prm (-cos θ) (sin θ) L) :
    ObtuseFive.MIw θ (L, uDiag θ L, vDiag θ L) = 0 ∧
      ObtuseFive.MRw θ (L, uDiag θ L, vDiag θ L) = 0 := by
  have hs := hP.s_ne
  have hM := hP.setup ⟨hP.L_pos.le, le_rfl⟩
  have hcongr : ∀ T : ℝ → ℝ,
      (∫ x in (0 : ℝ)..L, ObtuseFive.Yw θ (uDiag θ L) (vDiag θ L) x * T x) =
        ∫ x in (0 : ℝ)..L, (FiveSofa.Moments.pw L (L1622.Y1 (-cos θ) (sin θ) L L)
          (L1622.Y2 (-cos θ) (sin θ) L L) x - 1) * T x := by
    intro T
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hP.L_pos.le] at hx
    rw [FiveSofa.Moments.MomentSetup.pw_of_le hx.2, ← gw_bridge hs L L x]
    simp [uDiag, vDiag]
  constructor
  · simp only [ObtuseFive.MIw]
    rw [hcongr sin]
    exact hM.sine
  · simp only [ObtuseFive.MRw]
    rw [hcongr cos, hM.cosine]
    simp [uDiag]

/-! ## Cramer's rule -/

/-- `MIw θ (L, 0, 0)`. -/
def I0 (θ L : ℝ) : ℝ := ObtuseFive.MIw θ (L, 0, 0)

/-- `MRw θ (L, 0, 0)`. -/
def R0 (θ L : ℝ) : ℝ := ObtuseFive.MRw θ (L, 0, 0)

/-- The moment determinant (the closed form of `momDet_eq`). -/
def Dm (θ L : ℝ) : ℝ :=
  (-(ObtuseFive.Iuw θ L) * ObtuseFive.Jvw θ L + ObtuseFive.Ivw θ L * ObtuseFive.Juw θ L) /
      (2 * sin θ) + sin θ * ObtuseFive.Ivw θ L

/-- Cramer's rule for `u`. -/
def uCr (θ L : ℝ) : ℝ :=
  (ObtuseFive.Ivw θ L * R0 θ L - ObtuseFive.Jvw θ L * I0 θ L) / Dm θ L

/-- Cramer's rule for `v`. -/
def vCr (θ L : ℝ) : ℝ :=
  ((-(ObtuseFive.Juw θ L / (2 * sin θ)) - sin θ) * I0 θ L +
      ObtuseFive.Iuw θ L / (2 * sin θ) * R0 θ L) / Dm θ L

theorem Dm_pos {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL1 : L ≤ 1) : 0 < Dm θ L := by
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_Icc hθ
  have h := ObtuseFive.momDet_pos hs ht0 ht1 hs2 (w := (L, 0, 0)) hL0 hL1
  rw [ObtuseFive.momDet_eq hs.ne'] at h
  exact h

theorem cramer_alg {s I0 R0 Iv Iu Jv Ju u v D : ℝ}
    (hD : D = (-Iu * Jv + Iv * Ju) / (2 * s) + s * Iv) (hD0 : D ≠ 0)
    (h1 : I0 + v * Iv - u / (2 * s) * Iu = 0) (h2 : R0 + v * Jv - u / (2 * s) * Ju - s * u = 0) :
    u = (Iv * R0 - Jv * I0) / D ∧ v = ((-(Ju / (2 * s)) - s) * I0 + Iu / (2 * s) * R0) / D := by
  constructor
  · rw [eq_div_iff hD0, hD]
    linear_combination (-Iv) * h2 + Jv * h1
  · rw [eq_div_iff hD0, hD]
    linear_combination (Ju / (2 * s) + s) * h1 - Iu / (2 * s) * h2

theorem cramer {θ L u v : ℝ} (hs : sin θ ≠ 0) (hD : Dm θ L ≠ 0)
    (h1 : ObtuseFive.MIw θ (L, u, v) = 0) (h2 : ObtuseFive.MRw θ (L, u, v) = 0) :
    u = uCr θ L ∧ v = vCr θ L := by
  rw [ObtuseFive.MIw_affine hs] at h1
  rw [ObtuseFive.MRw_affine hs] at h2
  exact cramer_alg rfl hD h1 h2

/-- Near every `L ∈ (0, θ₂/2]`, the diagonal solution is given by Cramer's rule. -/
theorem diag_eventually {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) :
    ∀ᶠ y in 𝓝 L, Prm (-cos θ) (sin θ) y ∧ uDiag θ y = uCr θ y ∧ vDiag θ y = vCr θ y := by
  have hS : Ioo 0 (ThreePhaseMatch.θStar / 2) ∈ 𝓝 L := Ioo_mem_nhds hL0 (lt_θStar_half hL)
  filter_upwards [hS] with y hy
  have hP := prm_near hθ hy.1 hy.2
  obtain ⟨h1, h2⟩ := mom_diag hP
  have hD := (Dm_pos hθ hy.1 (hP.L_le.trans (by norm_num))).ne'
  exact ⟨hP, cramer hP.s_ne hD h1 h2⟩

/-! ## Derivatives of the coefficients -/

theorem hasDerivAt_int {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    HasDerivAt (fun L => ∫ x in (0 : ℝ)..L, f x) (f L) L :=
  (hf.integral_hasStrictDerivAt 0 L).hasDerivAt

section Coeff

variable {θ : ℝ} (hs : sin θ ≠ 0)
include hs

theorem contYw (u v : ℝ) : Continuous (ObtuseFive.Yw θ u v) := ObtuseFive.continuous_Yw θ u v

theorem hasDerivAt_I0 (L : ℝ) :
    HasDerivAt (I0 θ) (ObtuseFive.Yw θ 0 0 L * sin L) L := by
  have := hasDerivAt_int ((contYw hs 0 0).mul continuous_sin) L
  exact this

theorem hasDerivAt_R0 (L : ℝ) :
    HasDerivAt (R0 θ) (ObtuseFive.Yw θ 0 0 L * cos L) L := by
  have := (hasDerivAt_int ((contYw hs 0 0).mul continuous_cos) L).sub_const (sin θ * 0)
  exact this

theorem hasDerivAt_Ivw (L : ℝ) :
    HasDerivAt (ObtuseFive.Ivw θ) (exp (-(cos θ / sin θ) * L) * sin L) L :=
  hasDerivAt_int (by fun_prop) L

theorem hasDerivAt_Jvw (L : ℝ) :
    HasDerivAt (ObtuseFive.Jvw θ) (exp (-(cos θ / sin θ) * L) * cos L) L :=
  hasDerivAt_int (by fun_prop) L

theorem hasDerivAt_Iuw (L : ℝ) :
    HasDerivAt (ObtuseFive.Iuw θ) (ObtuseFive.Ew θ L * sin L) L :=
  hasDerivAt_int ((ObtuseFive.continuous_Ew hs).mul continuous_sin) L

theorem hasDerivAt_Juw (L : ℝ) :
    HasDerivAt (ObtuseFive.Juw θ) (ObtuseFive.Ew θ L * cos L) L :=
  hasDerivAt_int ((ObtuseFive.continuous_Ew hs).mul continuous_cos) L

theorem hasDerivAt_Dm (L : ℝ) : ∃ D', HasDerivAt (Dm θ) D' L :=
  ⟨_, (((((hasDerivAt_Iuw hs L).neg.mul (hasDerivAt_Jvw hs L)).add
    ((hasDerivAt_Ivw hs L).mul (hasDerivAt_Juw hs L))).div_const (2 * sin θ)).add
    ((hasDerivAt_Ivw hs L).const_mul (sin θ)))⟩

theorem hasDerivAt_uCr {L : ℝ} (hD : Dm θ L ≠ 0) : ∃ u', HasDerivAt (uCr θ) u' L := by
  obtain ⟨D', hD'⟩ := hasDerivAt_Dm hs L
  exact ⟨_, ((((hasDerivAt_Ivw hs L).mul (hasDerivAt_R0 hs L)).sub
    ((hasDerivAt_Jvw hs L).mul (hasDerivAt_I0 hs L))).div hD' hD)⟩

theorem hasDerivAt_vCr {L : ℝ} (hD : Dm θ L ≠ 0) : ∃ v', HasDerivAt (vCr θ) v' L := by
  obtain ⟨D', hD'⟩ := hasDerivAt_Dm hs L
  exact ⟨_, (((((hasDerivAt_Juw hs L).div_const (2 * sin θ)).neg.sub_const (sin θ)).mul
    (hasDerivAt_I0 hs L)).add (((hasDerivAt_Iuw hs L).div_const (2 * sin θ)).mul
    (hasDerivAt_R0 hs L))).div hD' hD⟩

end Coeff

/-! ## The diagonal solution is differentiable -/

section Diff

variable {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
include hθ hL0 hL

theorem prm_at : Prm (-cos θ) (sin θ) L := prm_near hθ hL0 (lt_θStar_half hL)

theorem hasDerivAt_uDiag : ∃ uL, HasDerivAt (uDiag θ) uL L := by
  have hP := prm_at hθ hL0 hL
  have hD := (Dm_pos hθ hL0 (hP.L_le.trans (by norm_num))).ne'
  obtain ⟨u', hu'⟩ := hasDerivAt_uCr hP.s_ne hD
  refine ⟨u', hu'.congr_of_eventuallyEq ?_⟩
  filter_upwards [diag_eventually hθ hL0 hL] with y hy using hy.2.1

theorem hasDerivAt_vDiag : ∃ vL, HasDerivAt (vDiag θ) vL L := by
  have hP := prm_at hθ hL0 hL
  have hD := (Dm_pos hθ hL0 (hP.L_le.trans (by norm_num))).ne'
  obtain ⟨v', hv'⟩ := hasDerivAt_vCr hP.s_ne hD
  refine ⟨v', hv'.congr_of_eventuallyEq ?_⟩
  filter_upwards [diag_eventually hθ hL0 hL] with y hy using hy.2.2

end Diff

end AngledSofa.Paper.L1623
