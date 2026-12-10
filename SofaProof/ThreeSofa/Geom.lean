import SofaProof.ThreeSofa.Params

/-!
# The boundary curves of the three-phase sofa (Section 13.3, Section 16.5.1)

For a three-phase datum `(θ, t₁)` with `ψ = θ - t₁` we use, in the frame of `Frame.lean`
(where `q(0) = 0` and the axis of symmetry is `x = x₀`):

* the outer arc `c_β(t) = (cx t, cy t)`, `c_β' = -ρ_β (cos t, sin t)` (Lemma 13.2.4(a)),
  extended smoothly past `ψ` by the same formula;
* the tail `E_D(t) = c_β(t) + (sin t, -cos t) = (ex t, ey t)`;
* the inner corner `q(t) = (Q0 t, Q1 t) = E_D(t) + s G(t) (cos t, sin t)`, `G(t) = F(θ - t)`,
  with `q' = (-(G cos (θ - t) + F cos t), G sin (θ - t) - F sin t)`.

We prove the facts about these curves that the slice description of the sofa needs: their
monotonicity in the height, the endpoint values, the height `H = q₂(θ/2) ≤ 1` of the niche,
and the width comparisons `c_β₁ ≤ E_D(0)₁ ≤ (left niche boundary) ≤ x₀`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

/-- First coordinate of the outer arc `c_β`, extended past `ψ` by its differential equation. -/
def cx (θ t₁ t : ℝ) : ℝ := Cb0 θ (threePhaseArm θ t₁) 0 - ∫ r in (0 : ℝ)..t, rho θ t₁ r * cos r

/-- Second coordinate of the outer arc `c_β`, extended past `ψ`. -/
def cy (θ t₁ t : ℝ) : ℝ := 1 - ∫ r in (0 : ℝ)..t, rho θ t₁ r * sin r

/-- First coordinate of the tail point `E_D(t) = c_β(t) + (sin t, -cos t)`. -/
def ex (θ t₁ t : ℝ) : ℝ := cx θ t₁ t + sin t

/-- Second coordinate of the tail point `E_D(t)`. -/
def ey (θ t₁ t : ℝ) : ℝ := cy θ t₁ t - cos t

/-- `G(t) = F(θ - t)`. -/
def GG (θ t₁ t : ℝ) : ℝ := FF θ t₁ (θ - t)

/-- The inner corner, first coordinate. -/
def qx (θ t₁ t : ℝ) : ℝ := Q0 θ (threePhaseArm θ t₁) t

/-- The inner corner, second coordinate. -/
def qy (θ t₁ t : ℝ) : ℝ := Q1 θ (threePhaseArm θ t₁) t

/-- The axis of symmetry `x = x₀`. -/
def x0 (θ t₁ : ℝ) : ℝ := mid θ (threePhaseArm θ t₁)

/-- The height `H = q₂(θ/2)` of the niche. -/
def Hn (θ t₁ : ℝ) : ℝ := qy θ t₁ (θ / 2)

/-- The left end `c_β(σ_c(y))₁` of the slice of the cap at height `y`. -/
def Lc (θ t₁ y : ℝ) : ℝ := cx θ t₁ (Function.invFunOn (cy θ t₁) (Icc 0 (θ - t₁)) y)

/-- The left end of the slice of the niche at height `y < H`: on the tail `E_D` below
`q₂(ψ)`, on the right half of the core above. -/
def Ln (θ t₁ y : ℝ) : ℝ :=
  if y ≤ qy θ t₁ (θ - t₁) then ex θ t₁ (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)) y)
  else qx θ t₁ (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) y)

theorem strictMonoOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx)

theorem strictAntiOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x < 0) : StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx)

theorem antitoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx)

theorem image_Icc_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hab hf)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm ⟨le_rfl, hab⟩ hx hx.1, hm hx ⟨hab, le_rfl⟩ hx.2⟩

theorem image_Icc_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b)) :
    f '' Icc a b = Icc (f b) (f a) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc' hab hf)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm hx ⟨hab, le_rfl⟩ hx.2, hm ⟨le_rfl, hab⟩ hx hx.1⟩

theorem int_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem int_split {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    ∫ x in a..c, f x = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem cos_nonneg_of {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ π / 2) : 0 ≤ cos r :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩

theorem cos_nonpos_of {r : ℝ} (h0 : π / 2 ≤ r) (h1 : r ≤ π) : cos r ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos])

theorem int_cos (a b : ℝ) : ∫ x in a..b, cos x = sin b - sin a := integral_cos

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem hasDerivAt_cx (t : ℝ) : HasDerivAt (cx θ t₁) (-(rho θ t₁ t * cos t)) t := by
  have h := ((H.continuous_rho.mul continuous_cos).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (h.const_sub _)

theorem hasDerivAt_cy (t : ℝ) : HasDerivAt (cy θ t₁) (-(rho θ t₁ t * sin t)) t := by
  have h := ((H.continuous_rho.mul continuous_sin).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (h.const_sub _)

theorem hasDerivAt_ex (t : ℝ) : HasDerivAt (ex θ t₁) ((1 - rho θ t₁ t) * cos t) t := by
  have h := (H.hasDerivAt_cx t).add (hasDerivAt_sin t)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_ey (t : ℝ) : HasDerivAt (ey θ t₁) ((1 - rho θ t₁ t) * sin t) t := by
  have h := (H.hasDerivAt_cy t).sub (hasDerivAt_cos t)
  exact h.congr_deriv (by ring)

theorem continuous_cx : Continuous (cx θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_cx t).continuousAt

theorem continuous_cy : Continuous (cy θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_cy t).continuousAt

theorem continuous_ex : Continuous (ex θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_ex t).continuousAt

theorem continuous_ey : Continuous (ey θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_ey t).continuousAt

theorem cx_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    cx θ t₁ t = Cb0 θ (threePhaseArm θ t₁) t := by
  have := H.Cb0_sub h0 ht; rw [cx]; linarith

theorem cy_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    cy θ t₁ t = Cb1 θ (threePhaseArm θ t₁) t := by
  have := H.Cb1_sub h0 ht; rw [cy, ← H.Cb1_zero]; linarith

theorem cx_zero : cx θ t₁ 0 = Cb0 θ (threePhaseArm θ t₁) 0 := by simp [cx]

theorem cy_zero : cy θ t₁ 0 = 1 := by simp [cy]

theorem cy_psi : cy θ t₁ (θ - t₁) = 0 := by rw [cy, H.integral_rho_sin, sub_self]

theorem ey_zero : ey θ t₁ 0 = 0 := by simp [ey, H.cy_zero]

theorem ex_zero : ex θ t₁ 0 = cx θ t₁ 0 := by simp [ex]

/-- `q₁ = c_β₁ + sin t + s G cos t`. -/
theorem qx_eq_Cb (t : ℝ) :
    qx θ t₁ t = Cb0 θ (threePhaseArm θ t₁) t + sin t + sin θ * GG θ t₁ t * cos t := by
  rw [qx, Q0, Cb0, GG, FF, mul_div_cancel₀ _ H.sin_ne]; ring

/-- `q₂ = c_β₂ - cos t + s G sin t`. -/
theorem qy_eq_Cb (t : ℝ) :
    qy θ t₁ t = Cb1 θ (threePhaseArm θ t₁) t - cos t + sin θ * GG θ t₁ t * sin t := by
  rw [qy, Q1, Cb1, GG, FF, mul_div_cancel₀ _ H.sin_ne]; ring

theorem qx_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    qx θ t₁ t = ex θ t₁ t + sin θ * GG θ t₁ t * cos t := by
  rw [H.qx_eq_Cb, ex, H.cx_eq h0 ht]

theorem qy_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    qy θ t₁ t = ey θ t₁ t + sin θ * GG θ t₁ t * sin t := by
  rw [H.qy_eq_Cb, ey, H.cy_eq h0 ht]

theorem GG_psi : GG θ t₁ (θ - t₁) = 0 := by rw [GG, sub_sub_cancel, H.FF_t1]

theorem qx_psi : qx θ t₁ (θ - t₁) = ex θ t₁ (θ - t₁) := by
  rw [H.qx_eq (by linarith [H.t1_lt, H.θ_pos]) le_rfl, H.GG_psi]; ring

theorem qy_psi : qy θ t₁ (θ - t₁) = ey θ t₁ (θ - t₁) := by
  rw [H.qy_eq (by linarith [H.t1_lt, H.θ_pos]) le_rfl, H.GG_psi]; ring

theorem ey_psi : ey θ t₁ (θ - t₁) = -cos (θ - t₁) := by rw [ey, H.cy_psi]; ring

theorem continuous_GG : Continuous (GG θ t₁) := by
  have := H.continuous_FF; unfold GG; fun_prop

theorem hasDerivAt_qx (t : ℝ) :
    HasDerivAt (qx θ t₁) (-(GG θ t₁ t * cos (θ - t) + FF θ t₁ t * cos t)) t := by
  have h := (hasDerivAt_Y0 θ H.continuous_arm t).sub
    (((hasDerivAt_cos t).const_mul (tan (θ / 2))).sub (hasDerivAt_sin t))
  refine h.congr_deriv ?_
  have hτ := tan_half_mul_sin_add_cos H.sin_ne
  have hs := H.sin_ne
  have e : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  simp only [GG, FF]
  rw [e, tan_half_eq hs]
  field_simp
  linear_combination cos t * sin_sq_add_cos_sq θ

theorem hasDerivAt_qy (t : ℝ) :
    HasDerivAt (qy θ t₁) (GG θ t₁ t * sin (θ - t) - FF θ t₁ t * sin t) t := by
  have h := (hasDerivAt_Y1 θ H.continuous_arm t).sub
    ((hasDerivAt_cos t).add ((hasDerivAt_sin t).const_mul (tan (θ / 2))))
  refine h.congr_deriv ?_
  have hτ := tan_half_mul_sin_add_cos H.sin_ne
  have hs := H.sin_ne
  have e : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  simp only [GG, FF]
  rw [e, tan_half_eq hs]
  field_simp
  linear_combination sin t * sin_sq_add_cos_sq θ

theorem continuous_qx : Continuous (qx θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_qx t).continuousAt

theorem continuous_qy : Continuous (qy θ t₁) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt_qy t).continuousAt

theorem qy_sym (t : ℝ) : qy θ t₁ (θ - t) = qy θ t₁ t := by
  rw [qy, qy, Q1, Q1, Y1_sub H.continuous_arm, cos_sub, sin_sub]
  have hτ := tan_half_mul_sin_add_cos H.sin_ne
  have hs := H.sin_ne
  rw [tan_half_eq hs]
  field_simp
  linear_combination (-sin t) * sin_sq_add_cos_sq θ


theorem qx_half : qx θ t₁ (θ / 2) = x0 θ t₁ := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [H.θ_pos, pi_pos], by linarith [H.lt]⟩
  rw [qx, x0, Q0, Y0_half H.continuous_arm, tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  ring

theorem rho_core {r : ℝ} (h : t₁ ≤ r) : rho θ t₁ r = (1 + FF θ t₁ r) / 2 := by
  unfold rho
  split_ifs with h'
  · rw [le_antisymm h' h, H.FF_t1]; ring
  · rfl

theorem rho_I {r : ℝ} (h : r ≤ t₁) : rho θ t₁ r = 1 / 2 := if_pos h

theorem psi_lt_pi : θ - t₁ < π := by linarith [H.t1_pos, H.lt]

theorem psi_pos : 0 < θ - t₁ := by linarith [H.t1_lt, H.θ_pos]

/-- `x₀ - q₁(κ) = ∫_{θ-κ}^κ F cos` for every `κ` (from `q₁' = -(G cos (θ - t) + F cos t)`). -/
theorem qx_add_integral (κ : ℝ) :
    qx θ t₁ κ + ∫ r in (θ - κ)..κ, FF θ t₁ r * cos r = x0 θ t₁ := by
  have hc : Continuous fun r => FF θ t₁ r * cos r := H.continuous_FF.mul continuous_cos
  have e : ∀ k, ∫ r in (θ - k)..k, FF θ t₁ r * cos r =
      (∫ r in (0 : ℝ)..k, FF θ t₁ r * cos r) - ∫ r in (0 : ℝ)..(θ - k), FF θ t₁ r * cos r :=
    fun k => (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hd : ∀ k, HasDerivAt (fun k => qx θ t₁ k + ∫ r in (θ - k)..k, FF θ t₁ r * cos r) 0 k := by
    intro k
    simp_rw [e]
    have h1 := (hc.integral_hasStrictDerivAt 0 k).hasDerivAt
    have h2 := ((hc.integral_hasStrictDerivAt 0 (θ - k)).hasDerivAt).comp k
      ((hasDerivAt_id k).const_sub θ)
    have := (H.hasDerivAt_qx k).add (h1.sub h2)
    refine this.congr_deriv ?_
    simp only [GG]
    ring_nf
  have hconst := is_const_of_deriv_eq_zero (fun k => (hd k).differentiableAt)
    (fun k => (hd k).deriv) κ (θ / 2)
  rw [hconst, show θ - θ / 2 = θ / 2 by ring, intervalIntegral.integral_same, add_zero,
    H.qx_half]

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1 h1' h2

theorem FF_core {t : ℝ} (ht1 : t₁ ≤ t) (ht2 : t ≤ θ - t₁) :
    0 ≤ FF θ t₁ t ∧ FF θ t₁ t ≤ 1 := by
  rw [H.FF_mid ht1 ht2]
  exact H.Fm_mem h1 h1' h2 (by rw [abs_le]; unfold hh; constructor <;> linarith)

theorem GG_core {t : ℝ} (ht1 : t₁ ≤ t) (ht2 : t ≤ θ - t₁) :
    0 ≤ GG θ t₁ t ∧ GG θ t₁ t ≤ 1 :=
  H.FF_core h1 h1' h2 (t := θ - t) (by linarith) (by linarith)

omit h1' h2 in
theorem FF_right_pos {t : ℝ} (hm : θ / 2 ≤ t) (ht2 : t ≤ θ - t₁) : 0 < FF θ t₁ t := by
  rw [H.FF_mid (by linarith [H.t1_lt]) ht2]
  have := H.Gm_ge_half h1 (ξ := -(t - θ / 2)) (by unfold hh; linarith) (by linarith)
  have e : Gm θ t₁ (-(t - θ / 2)) = Fm θ t₁ (t - θ / 2) := by simp only [Gm, Fm, neg_neg]
  rw [e] at this
  linarith

omit h1' h2 in
theorem GG_le_FF {t : ℝ} (hm : θ / 2 ≤ t) (ht2 : t ≤ θ - t₁) : GG θ t₁ t ≤ FF θ t₁ t := by
  have := H.diff_nonneg h1 (ξ := θ / 2 - t) (by linarith [H.t1_pos]) (by linarith)
  have e1 : Fm θ t₁ (θ / 2 - t) = GG θ t₁ t := by
    rw [GG, H.FF_mid (by linarith) (by linarith [H.t1_lt])]; congr 1; ring
  have e2 : Gm θ t₁ (θ / 2 - t) = FF θ t₁ t := by
    rw [H.FF_mid (by linarith [H.t1_lt]) ht2]; simp only [Gm, Fm]; congr 2; ring_nf
  linarith

theorem FF_lt_one {t : ℝ} (ht1 : t₁ ≤ t) (ht2 : t < θ - t₁) : FF θ t₁ t < 1 := by
  rcases h2 with h2 | h2
  · have hc : -(1 / 2) < cos θ := by
      have : cos (2 * π / 3) < cos θ :=
        cos_lt_cos_of_nonneg_of_le_pi H.θ_pos.le (by linarith [pi_pos]) h2
      have e : cos (2 * π / 3) = -(1 / 2) := by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      linarith
    have hmono : StrictMonoOn (Fm θ t₁) (Icc (-hh θ t₁) (hh θ t₁)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (H.hasDerivAt_Fm x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(H.hasDerivAt_Fm x).deriv]
      have hF := H.Fm_mem h1 h1' (Or.inl h2) (ξ := x) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      have hG := H.Fm_nonneg h1 (ξ := -x) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      have e : Gm θ t₁ x = Fm θ t₁ (-x) := by simp only [Gm, Fm]
      rw [← e] at hG
      have hc0 := H.cos_neg
      have : 0 < (1 + Gm θ t₁ x) / 2 + cos θ * Fm θ t₁ x := by nlinarith [hF.1, hF.2]
      exact div_pos this H.sin_pos
    have hlt := hmono ⟨by unfold hh; linarith, by unfold hh; linarith⟩
      ⟨by linarith [H.hh_pos], le_rfl⟩ (show t - θ / 2 < hh θ t₁ by unfold hh; linarith)
    rw [H.FF_mid ht1 ht2.le]
    have e : Fm θ t₁ (hh θ t₁) = G1 θ t₁ := by rw [Fm, H.Am_h, G1]
    linarith
  · have := h2 (θ - t) ⟨by linarith, by linarith⟩
    rwa [sub_sub_cancel] at this

theorem rho_lt_one {r : ℝ} (hr : r < θ - t₁) : rho θ t₁ r < 1 := by
  rcases le_or_gt r t₁ with h | h
  · rw [H.rho_I h]; norm_num
  · rw [H.rho_core h.le]; linarith [H.FF_lt_one h1 h1' h2 h.le hr]

theorem ey_strictMono : StrictMonoOn (ey θ t₁) (Icc 0 (θ - t₁)) :=
  strictMonoOn_of_hasDerivAt H.hasDerivAt_ey fun x hx => by
    have := H.rho_lt_one h1 h1' h2 hx.2
    have := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans H.psi_lt_pi)
    nlinarith

theorem cy_strictAnti : StrictAntiOn (cy θ t₁) (Icc 0 (θ - t₁)) :=
  strictAntiOn_of_hasDerivAt H.hasDerivAt_cy fun x hx => by
    have := H.rho_ge_half h1 h1' h2 hx.2.le
    have := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans H.psi_lt_pi)
    nlinarith

omit h1' h2 in
theorem qy_strictAnti : StrictAntiOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) :=
  strictAntiOn_of_hasDerivAt H.hasDerivAt_qy fun x hx => by
    have hF := H.FF_right_pos h1 hx.1.le hx.2.le
    have hGF := H.GG_le_FF h1 hx.1.le hx.2.le
    have hs1 : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.2, H.t1_pos])
      (by linarith [hx.1, H.lt, H.θ_pos])
    have hss : sin (θ - x) < sin x := by
      have e := sin_sub_sin x (θ - x)
      have : 0 < sin ((x - (θ - x)) / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
        (by linarith [hx.2, H.lt, H.t1_pos, H.θ_pos, pi_pos])
      have : 0 < cos ((x + (θ - x)) / 2) := cos_pos_of_mem_Ioo
        ⟨by linarith [H.θ_pos, pi_pos], by linarith [H.lt]⟩
      nlinarith
    nlinarith

theorem image_cy : cy θ t₁ '' Icc 0 (θ - t₁) = Icc 0 1 := by
  rw [image_Icc_of_antitoneOn H.psi_pos.le H.continuous_cy.continuousOn
    (H.cy_strictAnti h1 h1' h2).antitoneOn, H.cy_psi, H.cy_zero]

theorem image_ey : ey θ t₁ '' Icc 0 (θ - t₁) = Icc 0 (qy θ t₁ (θ - t₁)) := by
  rw [image_Icc_of_monotoneOn H.psi_pos.le H.continuous_ey.continuousOn
    (H.ey_strictMono h1 h1' h2).monotoneOn, H.ey_zero, H.qy_psi]

theorem image_qy : qy θ t₁ '' Icc (θ / 2) (θ - t₁) = Icc (qy θ t₁ (θ - t₁)) (Hn θ t₁) := by
  rw [image_Icc_of_antitoneOn (by linarith [H.t1_lt]) H.continuous_qy.continuousOn
    (H.qy_strictAnti h1).antitoneOn, Hn]

omit h1' h2 in
/-- `t₁ < θ - π/2`, i.e. `ψ > π/2`: from `G₁ > 0`. -/
theorem t1_lt_delta : t₁ < θ - π / 2 := by
  by_contra hle
  push Not at hle
  have hG := H.G1_mul
  have hpos : 0 < sin θ * sin t₁ * G1 θ t₁ := mul_pos (mul_pos H.sin_pos H.sin_t1_pos) h1
  have hcos : cos t₁ ≤ cos (θ - π / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [H.gt]) (by linarith [H.t1_lt, H.lt, H.θ_pos]) hle
  have hsin : sin (θ - π / 2) ≤ sin t₁ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [H.gt, pi_pos])
      (by linarith [H.t1_lt, H.lt]) hle
  rw [cos_sub_pi_div_two] at hcos
  rw [sin_sub_pi_div_two] at hsin
  unfold ThreePhaseMatch.bb at hG
  have hc := H.cos_neg
  have hs := H.sin_pos
  have hs1 : sin θ < 1 := by
    have := sin_le_one θ
    rcases this.lt_or_eq with h | h
    · exact h
    · have := sin_sq_add_cos_sq θ; rw [h] at this; nlinarith
  nlinarith

omit h1' h2 in
theorem psi_gt : π / 2 < θ - t₁ := by linarith [H.t1_lt_delta h1]

omit h1' h2 in
theorem qy_psi_pos : 0 < qy θ t₁ (θ - t₁) := by
  rw [H.qy_psi, H.ey_psi]
  have := cos_neg_of_pi_div_two_lt_of_lt (H.psi_gt h1) (by linarith [H.psi_lt_pi, pi_pos])
  linarith

omit h2 in
/-- `t₁ ≥ (θ - π/2)/2`: from `G₁ ≤ 1` and `cos θ < -1/4`. -/
theorem t1_ge_half_delta (hc4 : cos θ < -(1 / 4)) : (θ - π / 2) / 2 ≤ t₁ := by
  by_contra hlt
  push Not at hlt
  set w := (θ - π / 2) / 2 with hw
  have hw0 : 0 < w := by rw [hw]; linarith [H.gt]
  have hwπ : w < π / 4 := by rw [hw]; linarith [H.lt]
  have hθw : θ = 2 * w + π / 2 := by rw [hw]; ring
  have hsθ : sin θ = 2 * cos w ^ 2 - 1 := by rw [hθw, sin_add_pi_div_two, cos_two_mul]
  have hcθ : cos θ = -(2 * sin w * cos w) := by rw [hθw, cos_add_pi_div_two, sin_two_mul]
  have hG := H.G1_mul
  unfold ThreePhaseMatch.bb at hG
  have hσ : 0 < sin θ * sin t₁ := mul_pos H.sin_pos H.sin_t1_pos
  have hj : (1 / 2 - cos θ) * cos t₁ - 1 / 2 - 2 * sin θ * sin t₁ ≤ 0 := by nlinarith
  have hcos : cos w ≤ cos t₁ :=
    cos_le_cos_of_nonneg_of_le_pi H.t1_pos.le (by linarith [pi_pos]) hlt.le
  have hsin : sin t₁ ≤ sin w :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [H.t1_pos, pi_pos]) (by linarith [pi_pos])
      hlt.le
  have hbb : 0 < 1 / 2 - cos θ := by linarith [H.cos_neg]
  have hjw : (1 / 2 - cos θ) * cos w - 1 / 2 - 2 * sin θ * sin w ≤ 0 := by
    have := H.sin_pos
    nlinarith
  rw [hsθ, hcθ] at hjw
  have hS : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith [pi_pos])
  have hC : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hC1 : cos w ≤ 1 := cos_le_one w
  have hSC := sin_sq_add_cos_sq w
  have e : 2 * (1 + cos w) * ((1 / 2 - -(2 * sin w * cos w)) * cos w - 1 / 2 -
      2 * (2 * cos w ^ 2 - 1) * sin w) = sin w ^ 2 * (4 * sin w * (1 + cos w) - 1) := by
    linear_combination (-4 * cos w * sin w - 4 * sin w + 1) * hSC
  have h8 : 1 < 8 * sin w * cos w := by rw [hcθ] at hc4; linarith
  have h4 : 0 < 4 * sin w * (1 + cos w) - 1 := by nlinarith
  have : 0 < sin w ^ 2 * (4 * sin w * (1 + cos w) - 1) := by positivity
  nlinarith

/-- **The width estimate `1 - sin ψ ≤ (sin t₁)/2`** (the comparison used for (T3) and
Lemma 13.3.6). -/
theorem one_sub_sin_psi_le (hc4 : cos θ < -(1 / 4)) (hθ : θ ≤ 5 * π / 6) :
    1 - sin (θ - t₁) ≤ sin t₁ / 2 := by
  have hge := H.t1_ge_half_delta h1 h1' hc4
  have hlt := H.t1_lt_delta h1
  set d := θ - π / 2 - t₁ with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ t₁ := by rw [hd]; linarith
  have hd2 : d ≤ π / 6 := by rw [hd]; linarith
  have e : sin (θ - t₁) = cos d := by rw [show θ - t₁ = d + π / 2 by rw [hd]; ring, sin_add_pi_div_two]
  have hcos := one_sub_sq_div_two_le_cos (x := d)
  have hsin := mul_le_sin H.t1_pos.le (by linarith [H.t1_lt, H.lt])
  have hπ : π ^ 2 ≤ 12 := by nlinarith [pi_lt_d2, pi_pos]
  have hdd : d ^ 2 ≤ π / 6 * t₁ := by nlinarith
  have h2π : π / 6 * t₁ ≤ 2 / π * t₁ := by
    have := pi_pos
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) this]
    nlinarith [H.t1_pos]
  rw [e]
  linarith

theorem Hn_le_one : Hn θ t₁ ≤ 1 := by
  have hm0 : 0 ≤ θ / 2 := by linarith [H.θ_pos]
  have hmψ : θ / 2 ≤ θ - t₁ := by linarith [H.t1_lt]
  rw [Hn, H.qy_eq hm0 hmψ, ey, cy]
  have hrs : Continuous fun r => rho θ t₁ r * sin r := H.continuous_rho.mul continuous_sin
  have hI : ∫ r in (0 : ℝ)..(θ / 2), 1 / 2 * sin r ≤ ∫ r in (0 : ℝ)..(θ / 2), rho θ t₁ r * sin r :=
    int_le hm0 (by fun_prop) hrs fun r hr => by
      have := H.rho_ge_half h1 h1' h2 (hr.2.trans hmψ)
      have := sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, H.lt])
      nlinarith
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at hI
  have hG := (H.GG_core h1 h1' h2 (t := θ / 2) (by linarith [H.t1_lt]) hmψ).2
  have hG0 := (H.GG_core h1 h1' h2 (t := θ / 2) (by linarith [H.t1_lt]) hmψ).1
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have hS : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith [H.lt, pi_pos])
  have hC : 0 ≤ cos (θ / 2) := cos_nonneg_of hm0 (by linarith [H.lt])
  have hSC := sin_sq_add_cos_sq (θ / 2)
  rw [hsθ]
  have h3 : 2 * sin (θ / 2) * cos (θ / 2) * GG θ t₁ (θ / 2) * sin (θ / 2) ≤
      2 * sin (θ / 2) ^ 2 * cos (θ / 2) := by
    have : 0 ≤ 2 * sin (θ / 2) ^ 2 * cos (θ / 2) := by positivity
    nlinarith
  nlinarith [sq_nonneg (2 * cos (θ / 2) - 1)]

omit h1 h1' h2 in
/-- `ℓ = ∫₀^ψ ρ_β cos = (sin ψ)/2 + (1/2) ∫_{t₁}^ψ F cos`. -/
theorem ell_eq : ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r =
    sin (θ - t₁) / 2 + (∫ r in t₁..(θ - t₁), FF θ t₁ r * cos r) / 2 := by
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  rw [int_split hrc 0 t₁]
  have hA : ∫ r in (0 : ℝ)..t₁, rho θ t₁ r * cos r = ∫ r in (0 : ℝ)..t₁, 1 / 2 * cos r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le H.t1_pos.le] at hr
    simp only [H.rho_I hr.2]
  have hB : ∫ r in t₁..(θ - t₁), rho θ t₁ r * cos r =
      ∫ r in t₁..(θ - t₁), (1 / 2 * cos r + 1 / 2 * (FF θ t₁ r * cos r)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith [H.t1_lt])] at hr
    simp only [H.rho_core hr.1]; ring
  have hc2 : Continuous fun r => 1 / 2 * (FF θ t₁ r * cos r) := by
    have := H.continuous_FF; fun_prop
  rw [hA, hB, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun r => 1 / 2 * cos r).intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos, int_cos, sin_zero]
  ring

omit h1 h1' h2 in
/-- **`x₀ - E_D(0)₁ = ℓ`**: the axis is at distance `ℓ` from the base end. -/
theorem x0_sub_cx0 : x0 θ t₁ - cx θ t₁ 0 = ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r := by
  have h := H.qx_add_integral (θ - t₁)
  rw [sub_sub_cancel, H.qx_psi, ex, cx] at h
  have := H.ell_eq
  rw [H.cx_zero]
  linarith

variable (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2)
include hW

theorem sin_ge_of {r : ℝ} (h0 : π / 2 ≤ r) (h1 : r ≤ θ - t₁) : sin (θ - t₁) ≤ sin r := by
  rw [← sin_pi_sub, ← sin_pi_sub r]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [H.psi_lt_pi, pi_pos]) (by linarith) (by linarith)

theorem int_rho_cos_half_le : ∫ r in (0 : ℝ)..(π / 2), rho θ t₁ r * cos r ≤ 1 - sin t₁ / 2 := by
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  have hψ := H.psi_gt h1
  have ht : t₁ ≤ π / 2 := by linarith [H.t1_lt, H.lt]
  rw [int_split hrc 0 t₁]
  have hA : ∫ r in (0 : ℝ)..t₁, rho θ t₁ r * cos r = ∫ r in (0 : ℝ)..t₁, 1 / 2 * cos r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le H.t1_pos.le] at hr
    simp only [H.rho_I hr.2]
  have hB : ∫ r in t₁..(π / 2), rho θ t₁ r * cos r ≤ ∫ r in t₁..(π / 2), cos r :=
    int_le ht hrc continuous_cos fun r hr => by
      have := H.rho_le_one h1 h1' h2 (r := r) (by linarith [hr.2])
      have := cos_nonneg_of (by linarith [hr.1, H.t1_pos]) hr.2
      nlinarith
  rw [hA, intervalIntegral.integral_const_mul, int_cos, sin_zero]
  rw [int_cos, sin_pi_div_two] at hB
  linarith

theorem int_rho_cos_nonneg {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ θ - t₁) :
    0 ≤ ∫ u in (0 : ℝ)..r, rho θ t₁ u * cos u := by
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  rcases le_total r (π / 2) with h | h
  · refine intervalIntegral.integral_nonneg h0 fun u hu => ?_
    have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu.2])
    have := cos_nonneg_of hu.1 (hu.2.trans h)
    nlinarith
  · rw [int_split hrc 0 (π / 2)]
    have hA : ∫ u in (0 : ℝ)..(π / 2), 1 / 2 * cos u ≤ ∫ u in (0 : ℝ)..(π / 2), rho θ t₁ u * cos u :=
      int_le (by linarith [pi_pos]) (by fun_prop) hrc fun u hu => by
        have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu.2])
        have := cos_nonneg_of hu.1 hu.2
        nlinarith
    have hB : ∫ u in (π / 2)..r, cos u ≤ ∫ u in (π / 2)..r, rho θ t₁ u * cos u :=
      int_le h continuous_cos hrc fun u hu => by
        have := H.rho_le_one h1 h1' h2 (r := u) (hu.2.trans hr)
        have := cos_nonpos_of hu.1 (by linarith [hu.2, H.psi_lt_pi])
        nlinarith
    rw [intervalIntegral.integral_const_mul, int_cos, sin_zero, sin_pi_div_two] at hA
    rw [int_cos, sin_pi_div_two] at hB
    have := H.sin_ge_of h1 h1' h2 hW h hr
    have := H.sin_t1_pos
    have := sin_le_one t₁
    linarith

/-- **`c_β₁ ≤ E_D(0)₁`** on `[0, ψ]`. -/
theorem cx_le_cx0 {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ θ - t₁) : cx θ t₁ r ≤ cx θ t₁ 0 := by
  have := H.int_rho_cos_nonneg h1 h1' h2 hW h0 hr
  rw [cx, cx, intervalIntegral.integral_same]; linarith

/-- **`E_D(0)₁ ≤ E_D(τ)₁`** on `[0, ψ]`. -/
theorem cx0_le_ex {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ θ - t₁) : cx θ t₁ 0 ≤ ex θ t₁ τ := by
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  suffices ∫ r in (0 : ℝ)..τ, rho θ t₁ r * cos r ≤ sin τ by
    rw [ex, cx, cx, intervalIntegral.integral_same]; linarith
  rcases le_total τ (π / 2) with h | h
  · have := int_le h0 hrc continuous_cos fun u hu => by
      have := H.rho_le_one h1 h1' h2 (r := u) (hu.2.trans hτ)
      have := cos_nonneg_of hu.1 (hu.2.trans h)
      nlinarith
    rwa [int_cos, sin_zero, sub_zero] at this
  · rw [int_split hrc 0 (π / 2)]
    have hA := H.int_rho_cos_half_le h1 h1' h2 hW
    have hB : ∫ u in (π / 2)..τ, rho θ t₁ u * cos u ≤ ∫ u in (π / 2)..τ, (0 : ℝ) :=
      int_le h hrc continuous_const fun u hu => by
        have := H.rho_ge_half h1 h1' h2 (r := u) (hu.2.trans hτ)
        have := cos_nonpos_of hu.1 (by linarith [hu.2, H.psi_lt_pi])
        nlinarith
    rw [intervalIntegral.integral_zero] at hB
    have := H.sin_ge_of h1 h1' h2 hW h hτ
    linarith

omit hW in
theorem FFcos_nonneg {r : ℝ} (h0 : t₁ ≤ r) (h1r : r ≤ π / 2) : 0 ≤ FF θ t₁ r * cos r := by
  have := (H.FF_core h1 h1' h2 h0 (by linarith [H.psi_gt h1])).1
  have := cos_nonneg_of (by linarith [H.t1_pos]) h1r
  positivity

omit hW in
theorem ex_le_half {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ θ - t₁) : ex θ t₁ τ ≤ ex θ t₁ (π / 2) := by
  have hψ := H.psi_gt h1
  rcases le_total τ (π / 2) with h | h
  · refine monotoneOn_of_hasDerivAt H.hasDerivAt_ex (a := 0) (b := π / 2) (fun x hx => ?_)
      ⟨h0, h⟩ ⟨by linarith [pi_pos], le_rfl⟩ h
    have := H.rho_le_one h1 h1' h2 (r := x) (by linarith [hx.2])
    have := cos_nonneg_of hx.1.le hx.2.le
    nlinarith
  · refine antitoneOn_of_hasDerivAt H.hasDerivAt_ex (a := π / 2) (b := θ - t₁) (fun x hx => ?_)
      ⟨le_rfl, hψ.le⟩ ⟨h, hτ⟩ h
    have := H.rho_le_one h1 h1' h2 (r := x) hx.2.le
    have := cos_nonpos_of hx.1.le (by linarith [hx.2, H.psi_lt_pi])
    nlinarith

omit hW in
/-- **`E_D(τ)₁ ≤ x₀`**: the tail lies to the left of the axis. -/
theorem ex_le_x0 {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ θ - t₁) : ex θ t₁ τ ≤ x0 θ t₁ := by
  have hψ := H.psi_gt h1
  refine (H.ex_le_half h1 h1' h2 h0 hτ).trans ?_
  have e := H.qx_eq (t := π / 2) (by linarith [pi_pos]) hψ.le
  rw [cos_pi_div_two, mul_zero, add_zero] at e
  rw [← e, ← H.qx_add_integral (π / 2)]
  have : 0 ≤ ∫ r in (θ - π / 2)..(π / 2), FF θ t₁ r * cos r :=
    intervalIntegral.integral_nonneg (by linarith [H.lt]) fun r hr =>
      H.FFcos_nonneg h1 h1' h2 (by linarith [hr.1, H.t1_lt_delta h1]) hr.2
  linarith

omit hW in
/-- **`q₁(κ) ≤ x₀`** on the right half of the core. -/
theorem qx_le_x0 {κ : ℝ} (hm : θ / 2 ≤ κ) (hκ : κ ≤ θ - t₁) : qx θ t₁ κ ≤ x0 θ t₁ := by
  rcases le_total κ (π / 2) with h | h
  · rw [← H.qx_add_integral κ]
    have : 0 ≤ ∫ r in (θ - κ)..κ, FF θ t₁ r * cos r :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr =>
        H.FFcos_nonneg h1 h1' h2 (by linarith [hr.1]) (hr.2.trans h)
    linarith
  · rw [H.qx_eq (by linarith [H.θ_pos]) hκ]
    have hG := (H.GG_core h1 h1' h2 (t := κ) (by linarith [H.t1_lt]) hκ).1
    have hc := cos_nonpos_of h (by linarith [H.psi_lt_pi])
    have : sin θ * GG θ t₁ κ * cos κ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg H.sin_pos.le hG) hc
    have := H.ex_le_x0 h1 h1' h2 (τ := κ) (by linarith [H.θ_pos]) hκ
    linarith

/-- **`E_D(0)₁ ≤ q₁(κ)`** on the right half of the core. -/
theorem cx0_le_qx {κ : ℝ} (hm : θ / 2 ≤ κ) (hκ : κ ≤ θ - t₁) : cx θ t₁ 0 ≤ qx θ t₁ κ := by
  have hψ := H.psi_gt h1
  have ht2 : t₁ < π / 2 := by linarith [H.t1_lt, H.lt]
  have hFc : Continuous fun r => FF θ t₁ r * cos r := H.continuous_FF.mul continuous_cos
  have hq := H.qx_add_integral κ
  have hx := H.x0_sub_cx0
  have hl := H.ell_eq
  have hsplit := int_split hFc t₁ (θ - κ) κ
  have hA : 0 ≤ ∫ r in t₁..(θ - κ), FF θ t₁ r * cos r :=
    intervalIntegral.integral_nonneg (by linarith) fun r hr =>
      H.FFcos_nonneg h1 h1' h2 hr.1 (by linarith [hr.2, H.t1_pos, H.lt])
  have hX : ∫ r in t₁..κ, FF θ t₁ r * cos r ≤ ∫ r in t₁..(π / 2), FF θ t₁ r * cos r := by
    rcases le_total κ (π / 2) with h | h
    · rw [int_split hFc t₁ κ (π / 2)]
      have : 0 ≤ ∫ r in κ..(π / 2), FF θ t₁ r * cos r :=
        intervalIntegral.integral_nonneg h fun r hr =>
          H.FFcos_nonneg h1 h1' h2 (by linarith [hr.1, H.t1_lt]) hr.2
      linarith
    · rw [int_split hFc t₁ (π / 2) κ]
      have : ∫ r in (π / 2)..κ, FF θ t₁ r * cos r ≤ ∫ r in (π / 2)..κ, (0 : ℝ) :=
        int_le h hFc continuous_const fun r hr => by
          have := (H.FF_core h1 h1' h2 (t := r) (by linarith [hr.1, ht2])
            (hr.2.trans hκ)).1
          have := cos_nonpos_of hr.1 (by linarith [hr.2, H.psi_lt_pi])
          nlinarith
      rw [intervalIntegral.integral_zero] at this
      linarith
  have hX1 : ∫ r in t₁..(π / 2), FF θ t₁ r * cos r ≤ 1 - sin t₁ := by
    have := int_le (by linarith [ht2]) hFc continuous_cos (a := t₁) (b := π / 2)
      fun r hr => by
        have := (H.FF_core h1 h1' h2 (t := r) hr.1 (by linarith [hr.2])).2
        have := cos_nonneg_of (by linarith [hr.1, H.t1_pos]) hr.2
        nlinarith
    rwa [int_cos, sin_pi_div_two] at this
  have hY : sin (θ - t₁) - 1 ≤ ∫ r in (π / 2)..(θ - t₁), FF θ t₁ r * cos r := by
    have := int_le hψ.le continuous_cos hFc fun r hr => by
      have := (H.FF_core h1 h1' h2 (t := r) (by linarith [hr.1, ht2]) hr.2).2
      have := (H.FF_core h1 h1' h2 (t := r) (by linarith [hr.1, ht2]) hr.2).1
      have := cos_nonpos_of hr.1 (by linarith [hr.2, H.psi_lt_pi])
      nlinarith
    rwa [int_cos, sin_pi_div_two] at this
  have hsplit2 := int_split hFc t₁ (π / 2) (θ - t₁)
  linarith

end Hyp

end AngledSofa.ThreeSofa
