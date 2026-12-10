import SofaProof.ThreeSofa.Identity

/-!
# Facts for the swept niche of the three-phase sofa (Section 16.5.1)

* Phase I (Lemma 13.6.2 and Lemma 13.4.1, "The outer phase"): `f_I' > 0` on `[0, t₁]`, so
  `F < 0` before the cut; `g_I` is strictly concave there, so with `G(0) > 0` and `G(t₁) = G₁ > 0`
  we get `G > 0` on `[0, t₁]`.
* The height profile of the inner corner: `q₂' = G sin (θ - t) - F sin t > 0` on `(0, t₁)`, and
  by symmetry `q₂` rises strictly on `[0, θ/2]` from `q₂(0) = 0` to `H` and falls strictly on
  `[θ/2, θ]`.
* The clearances (N2) of the proof of Theorem 13.4.5: `B_{E_D(x)}(t) ≥ 0` for `x ∈ [0, ψ]`
  and all `t ∈ [0, θ]`; `B_{q(κ)}(t) ≥ 0` for `t ≤ κ` and `A_{q(κ)}(t) ≥ 0` for `t ≥ κ` on the
  core.  Hence the tail `E_D` and the core miss every open wedge.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set

set_option linter.unusedSectionVars false

/-- `B_p(t) = (p - c_β(t)) · u_β(t)`: the `β`-coordinate measured from the contact point. -/
theorem bW_eq_Cb' (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) :
    bW θ f t x y = -((x - Cb0 θ f t) * sin t) + (y - Cb1 θ f t) * cos t := by
  rw [bW, Cb0, Cb1]; ring

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem lam3_pos : 0 < lam3 θ t₁ := by
  unfold lam3
  have := H.cos_neg
  have : cos t₁ ≤ 1 := cos_le_one _
  exact div_pos (by linarith) (mul_pos (mul_pos two_pos H.sin_pos) H.sin_t1_pos)

theorem tau_mul : tan (θ / 2) * (1 + cos θ) = sin θ := by
  rw [tan_half_eq H.sin_ne]
  have hs := H.sin_ne
  field_simp
  linear_combination (-1) * sin_sq_add_cos_sq θ

/-- `f_I'(t₁) = 1 + G₁` (proof of Lemma 13.6.2). -/
theorem fI_deriv_t1 : -sin t₁ / (2 * sin θ) + lam3 θ t₁ * cos t₁ = 1 + G1 θ t₁ := by
  have hg : gI θ (lam3 θ t₁) t₁ =
      sin θ * (-sin t₁ / (2 * sin θ) + lam3 θ t₁ * cos t₁) - cos θ * fI θ (lam3 θ t₁) t₁ := by
    have hs := H.sin_ne
    unfold gI fI; rw [sin_sub]; field_simp; ring
  rw [H.fI_t1] at hg
  have hτ := H.tau_mul
  have hs := H.sin_ne
  unfold G1
  rw [hg]
  field_simp
  linear_combination 2 * hτ

theorem t1_lt_pi_div_two : t₁ < π / 2 := by linarith [H.t1_lt, H.lt]

/-- `f_I' > 0` on `[0, t₁]` (Lemma 13.4.1, "The outer phase"). -/
theorem fI_deriv_pos {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) (h1 : 0 < G1 θ t₁) :
    0 < -sin t / (2 * sin θ) + lam3 θ t₁ * cos t := by
  have e := H.fI_deriv_t1
  have hc : cos t₁ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [H.t1_lt_pi_div_two, pi_pos]) ht
  have hsn : sin t ≤ sin t₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    H.t1_lt_pi_div_two.le ht
  have hl := H.lam3_pos
  have hs := H.sin_pos
  have : sin t / (2 * sin θ) ≤ sin t₁ / (2 * sin θ) := by gcongr
  have : lam3 θ t₁ * cos t₁ ≤ lam3 θ t₁ * cos t := by gcongr
  have : -sin t / (2 * sin θ) = -(sin t / (2 * sin θ)) := by ring
  have : -sin t₁ / (2 * sin θ) = -(sin t₁ / (2 * sin θ)) := by ring
  linarith

theorem FF_I {t : ℝ} (ht : t ≤ t₁) : FF θ t₁ t = (fI θ (lam3 θ t₁) t - tan (θ / 2)) / sin θ := by
  rw [FF, H.arm_le ht]

theorem GG_I {t : ℝ} (ht : t ≤ t₁) : GG θ t₁ t = (gI θ (lam3 θ t₁) t - tan (θ / 2)) / sin θ := by
  rw [GG, FF, H.arm_ge (by linarith), sub_sub_cancel]

variable (h1 : 0 < G1 θ t₁)
include h1

/-- `F < 0` before the cut (Lemma 13.6.2). -/
theorem FF_I_neg {t : ℝ} (h0 : 0 ≤ t) (ht : t < t₁) : FF θ t₁ t < 0 := by
  have hm : StrictMonoOn (fI θ (lam3 θ t₁)) (Icc 0 t₁) :=
    strictMonoOn_of_hasDerivAt (hasDerivAt_fI θ _) fun x hx =>
      H.fI_deriv_pos hx.1.le hx.2.le h1
  have := hm ⟨h0, ht.le⟩ ⟨H.t1_pos.le, le_rfl⟩ ht
  rw [H.fI_t1] at this
  rw [H.FF_I ht.le]
  exact div_neg_of_neg_of_pos (by linarith) H.sin_pos

theorem FF_I_nonpos {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) : FF θ t₁ t ≤ 0 := by
  rcases ht.lt_or_eq with h | h
  · exact (H.FF_I_neg h1 h0 h).le
  · rw [h, H.FF_t1]

/-- `g_I'' < 0` on `[0, t₁]`: `g_I` is strictly concave (Lemma 13.4.1). -/
theorem gI_concave : ConcaveOn ℝ (Icc 0 t₁) (gI θ (lam3 θ t₁)) := by
  set l := lam3 θ t₁
  set d1 : ℝ → ℝ := fun t => -cos t / 2 + cos θ * sin t / (2 * sin θ) - l * cos (θ - t)
  have hd1 : ∀ t, HasDerivAt d1 (sin t / 2 + cos θ * cos t / (2 * sin θ) - l * sin (θ - t)) t := by
    intro t
    have h := (((hasDerivAt_cos t).neg.div_const 2).add
      (((hasDerivAt_sin t).const_mul (cos θ)).div_const (2 * sin θ))).sub
      (((hasDerivAt_id' t).const_sub θ).cos.const_mul l)
    refine h.congr_deriv ?_
    simp only [neg_neg]; ring
  have hderiv : ∀ t, deriv (gI θ l) t = d1 t := fun t => (hasDerivAt_gI θ l t).deriv
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 t₁)
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_gI θ l t).continuousAt).continuousOn
    (fun t _ => (hasDerivAt_gI θ l t).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  have ha : AntitoneOn d1 (Icc 0 t₁) := antitoneOn_of_hasDerivAt hd1 fun t ht => by
    have hpos := H.fI_deriv_pos ht.1.le ht.2.le h1
    have hs := H.sin_pos
    have hc := H.cos_neg
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos],
      by linarith [ht.2, H.t1_lt_pi_div_two]⟩
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (by linarith [ht.2, H.t1_lt_pi_div_two, pi_pos])
    have hl := H.lam3_pos
    have e : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
    have h3 : cos θ * cos t / (2 * sin θ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc.le hct) (by positivity)
    have h4 : l * (sin θ * cos t) ≤ l * sin (θ - t) := by
      rw [e]; nlinarith [mul_nonneg hl.le (mul_nonneg (neg_nonneg.2 hc.le) hst)]
    have h5 : sin θ * (-sin t / (2 * sin θ) + l * cos t) = -(sin t / 2) + l * (sin θ * cos t) := by
      field_simp
    nlinarith [mul_pos hs hpos]
  intro a ha' b hb' hab
  rw [hderiv, hderiv]
  exact ha (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb') hab

variable (hG0 : 0 < GG θ t₁ 0)
include hG0

/-- `G > 0` on phase I (Lemma 13.6.2). -/
theorem GG_I_pos {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) : 0 < GG θ t₁ t := by
  have hm := (H.gI_concave h1).min_le_of_mem_Icc ⟨le_rfl, H.t1_pos.le⟩ ⟨H.t1_pos.le, le_rfl⟩
    ⟨h0, ht⟩
  have e0 := H.GG_I (t := 0) H.t1_pos.le
  have e1 : GG θ t₁ t₁ = G1 θ t₁ := by rw [H.GG_I le_rfl, G1]
  rw [H.GG_I ht]
  rw [e0] at hG0
  rw [H.GG_I le_rfl] at e1
  have hs := H.sin_pos
  have a0 : tan (θ / 2) < gI θ (lam3 θ t₁) 0 := by
    have := (div_pos_iff_of_pos_right hs).1 hG0; linarith
  have a1 : tan (θ / 2) < gI θ (lam3 θ t₁) t₁ := by
    rw [← e1] at h1
    have := (div_pos_iff_of_pos_right hs).1 h1; linarith
  have : tan (θ / 2) < gI θ (lam3 θ t₁) t := lt_of_lt_of_le (lt_min a0 a1) hm
  exact div_pos (by linarith) hs

omit hG0 in
theorem GG_nonneg_core {t : ℝ} (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) (ht1 : t₁ ≤ t)
    (ht2 : t ≤ θ - t₁) : 0 ≤ GG θ t₁ t :=
  (H.GG_core h1 h1' h2 ht1 ht2).1

/-- `G ≥ 0` on `[0, ψ]`. -/
theorem GG_nonneg {t : ℝ} (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) (h0 : 0 ≤ t)
    (ht2 : t ≤ θ - t₁) : 0 ≤ GG θ t₁ t := by
  rcases le_total t t₁ with h | h
  · exact (H.GG_I_pos h1 hG0 h0 h).le
  · exact H.GG_nonneg_core h1 h1' h2 h ht2

/-! ### The height profile of the inner corner -/

omit h1 hG0 in
theorem qy_zero : qy θ t₁ 0 = 0 := by
  simp [qy, Q1, Y1_zero]

/-- `q₂` rises strictly on phase I. -/
theorem qy_strictMono_I : StrictMonoOn (qy θ t₁) (Icc 0 t₁) :=
  strictMonoOn_of_hasDerivAt H.hasDerivAt_qy fun x hx => by
    have hG := H.GG_I_pos h1 hG0 hx.1.le hx.2.le
    have hF := H.FF_I_nonpos h1 hx.1.le hx.2.le
    have hs1 : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.2, H.t1_lt, H.θ_pos])
      (by linarith [hx.1, H.lt])
    have hs2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le
      (by linarith [hx.2, H.t1_lt_pi_div_two, pi_pos])
    nlinarith [mul_pos hG hs1, mul_nonpos_of_nonpos_of_nonneg hF hs2]

omit hG0 in
theorem qy_strictMono_mid : StrictMonoOn (qy θ t₁) (Icc t₁ (θ / 2)) := by
  intro a ha b hb hab
  have := (H.qy_strictAnti h1) (a := θ - b) (b := θ - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  rwa [H.qy_sym, H.qy_sym] at this

/-- `q₂` rises strictly on `[0, θ/2]`. -/
theorem qy_strictMono : StrictMonoOn (qy θ t₁) (Icc 0 (θ / 2)) := by
  have e : Icc 0 (θ / 2) = Icc 0 t₁ ∪ Icc t₁ (θ / 2) :=
    (Icc_union_Icc_eq_Icc H.t1_pos.le H.t1_lt.le).symm
  rw [e]
  exact (H.qy_strictMono_I h1 hG0).union (H.qy_strictMono_mid h1)
    ⟨⟨H.t1_pos.le, le_rfl⟩, fun x hx => hx.2⟩ ⟨⟨le_rfl, H.t1_lt.le⟩, fun x hx => hx.1⟩

/-- `q₂` falls strictly on `[θ/2, θ]`. -/
theorem qy_strictAnti' : StrictAntiOn (qy θ t₁) (Icc (θ / 2) θ) := by
  intro a ha b hb hab
  have := (H.qy_strictMono h1 hG0) (a := θ - b) (b := θ - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  rwa [H.qy_sym, H.qy_sym] at this

/-- `q₂ ≤ H` on `[0, θ]`. -/
theorem qy_le_Hn {t : ℝ} (ht : t ∈ Icc 0 θ) : qy θ t₁ t ≤ Hn θ t₁ := by
  have hθ := H.θ_pos
  rcases le_total t (θ / 2) with h | h
  · exact (H.qy_strictMono h1 hG0).monotoneOn ⟨ht.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact (H.qy_strictAnti' h1 hG0).antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h

/-- `q₂ > 0` on `(0, θ)`. -/
theorem qy_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < qy θ t₁ t := by
  rcases le_total t (θ / 2) with h | h
  · have := (H.qy_strictMono h1 hG0) ⟨le_rfl, by linarith [H.θ_pos]⟩ ⟨ht.1.le, h⟩ ht.1
    rwa [H.qy_zero] at this
  · have := (H.qy_strictAnti' h1 hG0) ⟨h, ht.2.le⟩ ⟨by linarith [H.θ_pos], le_rfl⟩ ht.2
    rw [← H.qy_sym, sub_self, H.qy_zero] at this
    exact this

/-! ### The clearances (N2) -/

omit h1 hG0 in
/-- The clearance `B_{E_D(x)}(t)` from a fixed contact point `(A, B)`, as a function of `x`, has
derivative `(1 - ρ_β(x)) sin (x - t)` (Lemma 13.2.5). -/
theorem hasDerivAt_clear (t A B x : ℝ) :
    HasDerivAt (fun x => -((ex θ t₁ x - A) * sin t) + (ey θ t₁ x - B) * cos t)
      ((1 - rho θ t₁ x) * sin (x - t)) x := by
  have h := (((H.hasDerivAt_ex x).sub_const A).mul_const (sin t)).neg.add
    (((H.hasDerivAt_ey x).sub_const B).mul_const (cos t))
  refine h.congr_deriv ?_
  rw [sin_sub]; ring

omit h1 hG0 in
/-- `E_D(x)` lies on the `β`-boundary line of `W(x)`. -/
theorem bW_ED_self {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ θ - t₁) :
    bW θ (threePhaseArm θ t₁) x (ex θ t₁ x) (ey θ t₁ x) = -1 := by
  rw [bW_eq_Cb', ← H.cx_eq h0 hx, ← H.cy_eq h0 hx, ex, ey]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq x

omit h1 hG0 in
/-- The inner corner lies on the `β`-boundary line of its wedge. -/
theorem bW_q_self (t : ℝ) : bW θ (threePhaseArm θ t₁) t (qx θ t₁ t) (qy θ t₁ t) = -1 := by
  rw [bW_eq_Q]; simp [qx, qy]

omit hG0 in
/-- **`B_{E_D(x)}(t) ≥ 0`** for `x ∈ [0, ψ]`, `t ∈ [0, θ]` (proof of Theorem 13.4.5). -/
theorem bW_tail_ge (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {x t : ℝ} (hx : x ∈ Icc 0 (θ - t₁))
    (ht : t ∈ Icc 0 θ) : -1 ≤ bW θ (threePhaseArm θ t₁) t (ex θ t₁ x) (ey θ t₁ x) := by
  have hψ := H.psi_pos
  have hψπ := H.psi_lt_pi
  set φ := fun x => -((ex θ t₁ x - Cb0 θ (threePhaseArm θ t₁) t) * sin t) +
    (ey θ t₁ x - Cb1 θ (threePhaseArm θ t₁) t) * cos t
  have hφ : ∀ x, HasDerivAt φ ((1 - rho θ t₁ x) * sin (x - t)) x := H.hasDerivAt_clear t _ _
  rw [bW_eq_Cb']
  change -1 ≤ φ x
  rcases le_total t (θ - t₁) with htψ | htψ
  · have hφt : φ t = -1 := by
      have := H.bW_ED_self ht.1 htψ
      rw [bW_eq_Cb'] at this; exact this
    rcases le_total t x with htx | hxt
    · have hm : MonotoneOn φ (Icc t (θ - t₁)) := monotoneOn_of_hasDerivAt hφ fun r hr =>
        mul_nonneg (by linarith [H.rho_le_one h1 h1' h2 hr.2.le])
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2, ht.1]))
      have := hm ⟨le_rfl, htψ⟩ ⟨htx, hx.2⟩ htx
      linarith
    · have ha : AntitoneOn φ (Icc 0 t) := antitoneOn_of_hasDerivAt hφ fun r hr =>
        mul_nonpos_of_nonneg_of_nonpos (by linarith [H.rho_le_one h1 h1' h2 (hr.2.le.trans htψ)])
          (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2]) (by linarith [hr.1, htψ]))
      have := ha ⟨hx.1, hxt⟩ ⟨ht.1, le_rfl⟩ hxt
      linarith
  · obtain ⟨hA, hB⟩ := H.Cb_const htψ
    have hφψ : φ (θ - t₁) = -cos (θ - t₁ - t) := by
      simp only [φ, hA, hB, ex, ey, ← H.cx_eq hψ.le le_rfl, ← H.cy_eq hψ.le le_rfl, cos_sub]
      ring
    have ha : AntitoneOn φ (Icc 0 (θ - t₁)) := antitoneOn_of_hasDerivAt hφ fun r hr =>
      mul_nonpos_of_nonneg_of_nonpos (by linarith [H.rho_le_one h1 h1' h2 hr.2.le])
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2]) (by linarith [hr.1, ht.2, H.lt]))
    have := ha hx ⟨hψ.le, le_rfl⟩ hx.2
    have := cos_le_one (θ - t₁ - t)
    linarith

omit hG0 in
/-- **`B_{q(κ)}(t) ≥ 0`** for `κ` on the core and `t ≤ κ` (proof of Theorem 13.4.5). -/
theorem bW_q_ge (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {κ t : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁))
    (ht : t ∈ Icc 0 κ) : -1 ≤ bW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) := by
  have hκ0 : 0 ≤ κ := H.t1_pos.le.trans hκ.1
  have e : bW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) =
      bW θ (threePhaseArm θ t₁) t (ex θ t₁ κ) (ey θ t₁ κ) + sin θ * GG θ t₁ κ * sin (κ - t) := by
    rw [H.qx_eq hκ0 hκ.2, H.qy_eq hκ0 hκ.2, bW, bW, sin_sub]; ring
  rw [e]
  have hB := H.bW_tail_ge h1 h1' h2 ⟨hκ0, hκ.2⟩ ⟨ht.1, ht.2.trans (hκ.2.trans (by linarith [H.t1_pos]))⟩
  have hG := H.GG_nonneg_core h1 h1' h2 hκ.1 hκ.2
  have hs : 0 ≤ sin (κ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by linarith [ht.1, hκ.2, H.psi_lt_pi])
  have := mul_nonneg (mul_nonneg H.sin_pos.le hG) hs
  linarith

omit hG0 in
/-- **`A_{q(κ)}(t) ≥ 0`** for `κ` on the core and `t ≥ κ`, by reflection. -/
theorem aW_q_ge (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {κ t : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁))
    (ht : t ∈ Icc κ θ) : -1 ≤ aW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) := by
  have e := bW_reflect H.continuous_arm (θ := θ) t (qx θ t₁ κ) (qy θ t₁ κ)
  have e1 : 2 * mid θ (threePhaseArm θ t₁) - qx θ t₁ κ = qx θ t₁ (θ - κ) := by
    rw [H.qx_sym κ]; rfl
  rw [e1] at e
  rw [← e, ← H.qy_sym κ]
  exact H.bW_q_ge h1 h1' h2 ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit hG0 in
/-- The tail `E_D` misses every open wedge. -/
theorem not_wedge_ED (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {x t : ℝ} (hx : x ∈ Icc 0 (θ - t₁))
    (ht : t ∈ Icc 0 θ) :
    ¬ (aW θ (threePhaseArm θ t₁) t (ex θ t₁ x) (ey θ t₁ x) < -1 ∧
      bW θ (threePhaseArm θ t₁) t (ex θ t₁ x) (ey θ t₁ x) < -1) := fun h => by
  linarith [H.bW_tail_ge h1 h1' h2 hx ht, h.2]

omit hG0 in
/-- The core misses every open wedge. -/
theorem not_wedge_q (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {κ t : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁))
    (ht : t ∈ Icc 0 θ) :
    ¬ (aW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) < -1 ∧
      bW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) < -1) := fun h => by
  rcases le_total t κ with h' | h'
  · linarith [H.bW_q_ge h1 h1' h2 hκ ⟨ht.1, h'⟩, h.2]
  · linarith [H.aW_q_ge h1 h1' h2 hκ ⟨h', ht.2⟩, h.1]


end Hyp

end AngledSofa.ThreeSofa
