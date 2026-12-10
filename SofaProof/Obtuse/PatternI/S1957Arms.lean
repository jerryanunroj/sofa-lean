import SofaProof.Obtuse.PatternI.P2086Props

/-!
# Lemma 19.5.6: the coupled arm estimates

Pure real analysis. Let `F, G` be nonnegative absolutely continuous functions on `[r, r + ℓ]`
with (19.12)
`sF' + uF ≥ (1 + min(1, G))/2` and `−sG' + uG ≥ (1 + min(1, F))/2` almost everywhere. Put
`Z(x) = ∫₀ˣ e^{−λv} dv/(2s) = (1 − e^{−λx})/(2u)` with `λ = u/s` (`P2086.Zarm`). For a multiple
`W = σZ` with `0 ≤ σ ≤ 1` and `w = W(ℓ) ≤ 2/3`, the reinforced estimate (19.13) holds:
`G(r + x) ≥ W(ℓ − x)/(1 − w/2) · (1 + W(x)/2)`, together with its reflection for `F`.

## Main statements

* `cmp_fwd`, `cmp_bwd`: the comparison principle for `sg' + ug ≥ 0` (forward) and
  `−sg' + ug ≥ 0` (backward).
* `arms_step`: one step of the proof of Lemma 19.5.6. If both arms dominate `mW` in their
  respective directions, they dominate `W(ℓ − x)(1 + m(W(ℓ) + W(x))/2)` and its reflection.
* `arms_reinforced`: **Lemma 19.5.6**, the reinforced estimate (19.13) for `W = σZ`.
* `lem1956fb : P2086.Lem1956fb`: the case `σ = 1`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set MeasureTheory Filter Topology
open AngledSofa.Obtuse.PatternI.P2086 (Zarm ac_exp_mul ac_le_of_deriv_nonneg
  ac_le_of_deriv_nonpos ac_of_contDiff)

/-! ## The comparison principle -/

lemma mem_uIcc_of_Ioo {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Ioo a b) : x ∈ uIcc a b := by
  rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx

/-- Forward comparison: if `g` is absolutely continuous on `[a, b]`, `g(a) ≥ 0` and
`sg' + ug ≥ 0` a.e., then `g ≥ 0` on `[a, b]`. -/
theorem cmp_fwd {g : ℝ → ℝ} {a b s u : ℝ} (hs : 0 < s) (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ x, x ∈ Ioo a b → 0 ≤ s * deriv g x + u * g x) (ha : 0 ≤ g a) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have hk := ac_exp_mul (hg.mono hsub) (u / s)
  have key := ac_le_of_deriv_nonneg hk hx.1 (by
    filter_upwards [hd, hg.ae_differentiableAt] with y hy hdy hyI
    have hyI' : y ∈ Ioo a b := ⟨hyI.1, hyI.2.trans_le hx.2⟩
    have hD := (hdy (mem_uIcc_of_Ioo hab hyI')).hasDerivAt
    rw [(P2086.hasDerivAt_exp_mul hD (u / s)).deriv]
    have h1 := hy hyI'
    have : 0 ≤ u / s * g y + deriv g y := by
      have : u / s * g y + deriv g y = (s * deriv g y + u * g y) / s := by field_simp; ring
      rw [this]; exact div_nonneg h1 hs.le
    exact mul_nonneg (exp_pos _).le this)
  have h0 : 0 ≤ exp (u / s * a) * g a := mul_nonneg (exp_pos _).le ha
  exact (mul_nonneg_iff_of_pos_left (exp_pos (u / s * x))).1 (h0.trans key)

/-- Backward comparison: if `g` is absolutely continuous on `[a, b]`, `g(b) ≥ 0` and
`−sg' + ug ≥ 0` a.e., then `g ≥ 0` on `[a, b]`. -/
theorem cmp_bwd {g : ℝ → ℝ} {a b s u : ℝ} (hs : 0 < s) (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ x, x ∈ Ioo a b → 0 ≤ -(s * deriv g x) + u * g x) (hb : 0 ≤ g b) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  have hsub : uIcc x b ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl
  have hk := ac_exp_mul (hg.mono hsub) (-(u / s))
  have key := ac_le_of_deriv_nonpos hk hx.2 (by
    filter_upwards [hd, hg.ae_differentiableAt] with y hy hdy hyI
    have hyI' : y ∈ Ioo a b := ⟨hx.1.trans_lt hyI.1, hyI.2⟩
    have hD := (hdy (mem_uIcc_of_Ioo hab hyI')).hasDerivAt
    rw [(P2086.hasDerivAt_exp_mul hD (-(u / s))).deriv]
    have h1 := hy hyI'
    have : -(u / s) * g y + deriv g y ≤ 0 := by
      have : -(u / s) * g y + deriv g y = -((-(s * deriv g y) + u * g y) / s) := by
        field_simp; ring
      rw [this]; exact neg_nonpos.2 (div_nonneg h1 hs.le)
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this)
  have h0 : 0 ≤ exp (-(u / s) * b) * g b := mul_nonneg (exp_pos _).le hb
  exact (mul_nonneg_iff_of_pos_left (exp_pos (-(u / s) * x))).1 (h0.trans key)

/-! ## The comparison arm `W = σZ` -/

/-- The comparison arm `W = σZ` of Lemma 19.5.6. -/
def Wsig (σ s u x : ℝ) : ℝ := σ * Zarm s u x

variable {σ s u : ℝ}

lemma zarm_zero (s u : ℝ) : Zarm s u 0 = 0 := by simp [Zarm]

lemma zarm_nonneg (hs : 0 < s) (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Zarm s u x := by
  unfold Zarm
  apply div_nonneg _ (by positivity)
  have : exp (-(u / s) * x) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ u / s * x := by positivity
    linarith
  linarith

lemma zarm_mono (hs : 0 < s) (hu : 0 < u) {x y : ℝ} (hxy : x ≤ y) :
    Zarm s u x ≤ Zarm s u y := by
  unfold Zarm
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : exp (-(u / s) * y) ≤ exp (-(u / s) * x) := by
    rw [exp_le_exp]
    have : 0 ≤ u / s := by positivity
    nlinarith
  linarith

lemma hasDerivAt_zarm (hs : s ≠ 0) (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (Zarm s u) (exp (-(u / s) * x) / (2 * s)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(u / s) * x) (-(u / s)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(u / s))
  have h2 := (h1.exp.const_sub 1).div_const (2 * u)
  show HasDerivAt (fun x => (1 - exp (-(u / s) * x)) / (2 * u)) _ x
  refine h2.congr_deriv ?_
  field_simp

lemma wsig_zero (σ s u : ℝ) : Wsig σ s u 0 = 0 := by simp [Wsig, zarm_zero]

lemma wsig_nonneg (hσ : 0 ≤ σ) (hs : 0 < s) (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Wsig σ s u x := mul_nonneg hσ (zarm_nonneg hs hu hx)

lemma wsig_mono (hσ : 0 ≤ σ) (hs : 0 < s) (hu : 0 < u) {x y : ℝ} (hxy : x ≤ y) :
    Wsig σ s u x ≤ Wsig σ s u y := mul_le_mul_of_nonneg_left (zarm_mono hs hu hxy) hσ

lemma hasDerivAt_wsig (hs : s ≠ 0) (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (Wsig σ s u) (σ * (exp (-(u / s) * x) / (2 * s))) x :=
  (hasDerivAt_zarm hs hu x).const_mul σ

lemma contDiff_wsig (σ s u : ℝ) : ContDiff ℝ 1 (Wsig σ s u) := by
  unfold Wsig Zarm; fun_prop

/-- `e^{−λx}` splits the exponential at `ℓ`. -/
lemma exp_split (s u ℓ x : ℝ) :
    exp (-(u / s) * ℓ) = exp (-(u / s) * (ℓ - x)) * exp (-(u / s) * x) := by
  rw [← exp_add]; ring_nf

/-! ## One step of the proof -/

/-- The hypotheses of Lemma 19.5.6 on `[r, r + ℓ]`, for the comparison arm `W = σZ`. -/
structure ArmHyp (F G : ℝ → ℝ) (r ℓ s u σ : ℝ) : Prop where
  hs : 0 < s
  hu : 0 < u
  hℓ : 0 ≤ ℓ
  σ0 : 0 ≤ σ
  σ1 : σ ≤ 1
  acF : AbsolutelyContinuousOnInterval F r (r + ℓ)
  acG : AbsolutelyContinuousOnInterval G r (r + ℓ)
  nn : ∀ t ∈ Icc r (r + ℓ), 0 ≤ F t ∧ 0 ≤ G t
  dF : ∀ᵐ t, t ∈ Ioo r (r + ℓ) → (1 + min 1 (G t)) / 2 ≤ s * deriv F t + u * F t
  dG : ∀ᵐ t, t ∈ Ioo r (r + ℓ) → (1 + min 1 (F t)) / 2 ≤ -(s * deriv G t) + u * G t

variable {F G : ℝ → ℝ} {r ℓ : ℝ}

/-- The lower function for `G` in the step with multiplier `m`. -/
def lowG (σ s u ℓ m r y : ℝ) : ℝ :=
  Wsig σ s u (ℓ - (y - r)) * (1 + m * (Wsig σ s u ℓ + Wsig σ s u (y - r)) / 2)

/-- The lower function for `F` in the step with multiplier `m`. -/
def lowF (σ s u ℓ m r y : ℝ) : ℝ :=
  Wsig σ s u (y - r) * (1 + m * (Wsig σ s u ℓ + Wsig σ s u (ℓ - (y - r))) / 2)

lemma hasDerivAt_lowG (hs : 0 < s) (hu : 0 < u) (m y : ℝ) :
    HasDerivAt (lowG σ s u ℓ m r)
      (-(σ * (exp (-(u / s) * (ℓ - (y - r))) / (2 * s))) *
          (1 + m * (Wsig σ s u ℓ + Wsig σ s u (y - r)) / 2) +
        Wsig σ s u (ℓ - (y - r)) * (m * (σ * (exp (-(u / s) * (y - r)) / (2 * s))) / 2)) y := by
  have hi1 : HasDerivAt (fun y : ℝ => ℓ - (y - r)) (-1) y := by
    simpa using ((hasDerivAt_id y).sub_const r).const_sub ℓ
  have hi2 : HasDerivAt (fun y : ℝ => y - r) 1 y := by
    simpa using (hasDerivAt_id y).sub_const r
  have h1 := (hasDerivAt_wsig (σ := σ) hs.ne' hu.ne' (ℓ - (y - r))).comp y hi1
  have h2 := (hasDerivAt_wsig (σ := σ) hs.ne' hu.ne' (y - r)).comp y hi2
  have h3 := ((h2.const_add (Wsig σ s u ℓ)).const_mul m).div_const 2 |>.const_add 1
  refine (h1.mul h3).congr_deriv ?_
  simp only [Function.comp_def]
  ring

lemma hasDerivAt_lowF (hs : 0 < s) (hu : 0 < u) (m y : ℝ) :
    HasDerivAt (lowF σ s u ℓ m r)
      (σ * (exp (-(u / s) * (y - r)) / (2 * s)) *
          (1 + m * (Wsig σ s u ℓ + Wsig σ s u (ℓ - (y - r))) / 2) +
        Wsig σ s u (y - r) *
          (m * (-(σ * (exp (-(u / s) * (ℓ - (y - r))) / (2 * s)))) / 2)) y := by
  have hi1 : HasDerivAt (fun y : ℝ => ℓ - (y - r)) (-1) y := by
    simpa using ((hasDerivAt_id y).sub_const r).const_sub ℓ
  have hi2 : HasDerivAt (fun y : ℝ => y - r) 1 y := by
    simpa using (hasDerivAt_id y).sub_const r
  have h1 := (hasDerivAt_wsig (σ := σ) hs.ne' hu.ne' (ℓ - (y - r))).comp y hi1
  have h2 := (hasDerivAt_wsig (σ := σ) hs.ne' hu.ne' (y - r)).comp y hi2
  have h3 := ((h1.const_add (Wsig σ s u ℓ)).const_mul m).div_const 2 |>.const_add 1
  refine (h2.mul h3).congr_deriv ?_
  simp only [Function.comp_def]
  ring

/-- The lower function for `G` solves `−sL' + uL = σ(1 + mW(x))/2`. -/
lemma lowG_ode (hs : 0 < s) (hu : 0 < u) (m y : ℝ) :
    -(s * (-(σ * (exp (-(u / s) * (ℓ - (y - r))) / (2 * s))) *
          (1 + m * (Wsig σ s u ℓ + Wsig σ s u (y - r)) / 2) +
        Wsig σ s u (ℓ - (y - r)) * (m * (σ * (exp (-(u / s) * (y - r)) / (2 * s))) / 2))) +
      u * lowG σ s u ℓ m r y = σ * (1 + m * Wsig σ s u (y - r)) / 2 := by
  unfold lowG Wsig Zarm
  rw [exp_split s u ℓ (y - r)]
  generalize exp (-(u / s) * (ℓ - (y - r))) = E1
  generalize exp (-(u / s) * (y - r)) = E2
  field_simp
  ring

/-- The lower function for `F` solves `sL' + uL = σ(1 + mW(ℓ − x))/2`. -/
lemma lowF_ode (hs : 0 < s) (hu : 0 < u) (m y : ℝ) :
    s * (σ * (exp (-(u / s) * (y - r)) / (2 * s)) *
          (1 + m * (Wsig σ s u ℓ + Wsig σ s u (ℓ - (y - r))) / 2) +
        Wsig σ s u (y - r) *
          (m * (-(σ * (exp (-(u / s) * (ℓ - (y - r))) / (2 * s)))) / 2)) +
      u * lowF σ s u ℓ m r y = σ * (1 + m * Wsig σ s u (ℓ - (y - r))) / 2 := by
  unfold lowF Wsig Zarm
  rw [exp_split s u ℓ (y - r)]
  generalize exp (-(u / s) * (ℓ - (y - r))) = E1
  generalize exp (-(u / s) * (y - r)) = E2
  field_simp
  ring

lemma contDiff_lowG (σ s u ℓ m r : ℝ) : ContDiff ℝ 1 (lowG σ s u ℓ m r) := by
  unfold lowG Wsig Zarm; fun_prop

lemma contDiff_lowF (σ s u ℓ m r : ℝ) : ContDiff ℝ 1 (lowF σ s u ℓ m r) := by
  unfold lowF Wsig Zarm; fun_prop

/-- **One step of the proof of Lemma 19.5.6.** If `F(r + v) ≥ mW(v)` and `G(r + v) ≥ mW(ℓ − v)`
with `mW(ℓ) ≤ 1`, then `G(r + x) ≥ W(ℓ − x)(1 + m(W(ℓ) + W(x))/2)` and the reflection for `F`.
-/
theorem arms_step (h : ArmHyp F G r ℓ s u σ) {m : ℝ} (hm0 : 0 ≤ m)
    (hmw : m * Wsig σ s u ℓ ≤ 1)
    (hyp : ∀ v ∈ Icc 0 ℓ, m * Wsig σ s u v ≤ F (r + v) ∧ m * Wsig σ s u (ℓ - v) ≤ G (r + v)) :
    ∀ x ∈ Icc 0 ℓ, lowG σ s u ℓ m r (r + x) ≤ G (r + x) ∧
      lowF σ s u ℓ m r (r + x) ≤ F (r + x) := by
  have hs := h.hs
  have hu := h.hu
  have hab : r ≤ r + ℓ := by linarith [h.hℓ]
  -- the bound `min(1, ·) ≥ mW` at an interior point
  have hmin : ∀ y ∈ Ioo r (r + ℓ),
      m * Wsig σ s u (y - r) ≤ min 1 (F y) ∧ m * Wsig σ s u (ℓ - (y - r)) ≤ min 1 (G y) := by
    intro y hy
    have hv : y - r ∈ Icc 0 ℓ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := hyp (y - r) hv
    have hy' : r + (y - r) = y := by ring
    rw [hy'] at h1
    have hW1 : m * Wsig σ s u (y - r) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (wsig_mono h.σ0 hs hu hv.2) hm0).trans hmw
    have hW2 : m * Wsig σ s u (ℓ - (y - r)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (wsig_mono h.σ0 hs hu (by linarith [hv.1])) hm0).trans hmw
    exact ⟨le_min hW1 h1.1, le_min hW2 h1.2⟩
  have hGlow : ∀ y ∈ Icc r (r + ℓ), 0 ≤ G y - lowG σ s u ℓ m r y := by
    refine cmp_bwd (u := u) hs hab (h.acG.fun_sub (ac_of_contDiff (contDiff_lowG _ _ _ _ _ _)))
      ?_ ?_
    · filter_upwards [h.dG, h.acG.ae_differentiableAt] with y hy hdy hyI
      have hD := ((hdy (mem_uIcc_of_Ioo hab hyI)).hasDerivAt).sub (hasDerivAt_lowG (σ := σ) (ℓ := ℓ) (r := r) hs hu m y)
      rw [show deriv (fun y => G y - lowG σ s u ℓ m r y) y = _ from hD.deriv]
      have e := lowG_ode (σ := σ) (ℓ := ℓ) (r := r) hs hu m y
      have h1 := hy hyI
      have h2 := (hmin y hyI).1
      have hWn : 0 ≤ Wsig σ s u (y - r) := wsig_nonneg h.σ0 hs hu (by linarith [hyI.1])
      have h3 : σ * (1 + m * Wsig σ s u (y - r)) ≤ 1 + m * Wsig σ s u (y - r) := by
        have : 0 ≤ 1 + m * Wsig σ s u (y - r) := by positivity
        nlinarith [h.σ1]
      nlinarith
    · have : r + ℓ - r = ℓ := by ring
      simp only [lowG, this, sub_self, wsig_zero, zero_mul, sub_zero]
      exact (h.nn (r + ℓ) ⟨hab, le_rfl⟩).2
  have hFlow : ∀ y ∈ Icc r (r + ℓ), 0 ≤ F y - lowF σ s u ℓ m r y := by
    refine cmp_fwd (u := u) hs hab (h.acF.fun_sub (ac_of_contDiff (contDiff_lowF _ _ _ _ _ _)))
      ?_ ?_
    · filter_upwards [h.dF, h.acF.ae_differentiableAt] with y hy hdy hyI
      have hD := ((hdy (mem_uIcc_of_Ioo hab hyI)).hasDerivAt).sub (hasDerivAt_lowF (σ := σ) (ℓ := ℓ) (r := r) hs hu m y)
      rw [show deriv (fun y => F y - lowF σ s u ℓ m r y) y = _ from hD.deriv]
      have e := lowF_ode (σ := σ) (ℓ := ℓ) (r := r) hs hu m y
      have h1 := hy hyI
      have h2 := (hmin y hyI).2
      have hWn : 0 ≤ Wsig σ s u (ℓ - (y - r)) := wsig_nonneg h.σ0 hs hu (by linarith [hyI.2])
      have h3 : σ * (1 + m * Wsig σ s u (ℓ - (y - r))) ≤ 1 + m * Wsig σ s u (ℓ - (y - r)) := by
        have : 0 ≤ 1 + m * Wsig σ s u (ℓ - (y - r)) := by positivity
        nlinarith [h.σ1]
      nlinarith
    · simp only [lowF, sub_self, wsig_zero, zero_mul, sub_zero]
      exact (h.nn r ⟨le_rfl, hab⟩).1
  intro x hx
  have hy : r + x ∈ Icc r (r + ℓ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨by linarith [hGlow _ hy], by linarith [hFlow _ hy]⟩

/-! ## The reinforced estimate -/

/-- The multipliers `m_n = (1 − (w/2)ⁿ)/(1 − w/2)` of the iteration, increasing to
`m_* = (1 − w/2)⁻¹`. -/
def mseq (w : ℝ) (n : ℕ) : ℝ := (1 - (w / 2) ^ n) / (1 - w / 2)

lemma mseq_succ {w : ℝ} (hw : w ≠ 2) (n : ℕ) : mseq w (n + 1) = 1 + mseq w n * w / 2 := by
  have : 1 - w / 2 ≠ 0 := by intro h; apply hw; linarith
  unfold mseq
  field_simp
  ring

lemma mseq_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 2 / 3) (n : ℕ) :
    0 ≤ mseq w n ∧ mseq w n * w ≤ 1 := by
  have hq0 : 0 ≤ w / 2 := by linarith
  have hq1 : w / 2 ≤ 1 := by linarith
  have hp0 : 0 ≤ (w / 2) ^ n := pow_nonneg hq0 n
  have hp1 : (w / 2) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  have hd : 0 < 1 - w / 2 := by linarith
  unfold mseq
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_mul_eq_mul_div, div_le_one hd]
  nlinarith

lemma tendsto_mseq {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 2 / 3) :
    Tendsto (mseq w) atTop (𝓝 (1 / (1 - w / 2))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := w / 2) (by linarith) (by linarith)
  have := (h.const_sub 1).div_const (1 - w / 2)
  have e : mseq w = fun n : ℕ => (1 - (w / 2) ^ n) / (1 - w / 2) := rfl
  rw [e]
  simpa using this

/-- **Lemma 19.5.6** (coupled arm estimates), the reinforced estimate (19.13) for `W = σZ`:
"If `w = W(h) ≤ 2/3`, the two estimates reinforce one another, giving
`G(r + x) ≥ W(h − x)/(1 − w/2) · (1 + W(x)/2)` and its reflection." -/
theorem arms_reinforced (h : ArmHyp F G r ℓ s u σ) (hw : Wsig σ s u ℓ ≤ 2 / 3) :
    ∀ x ∈ Icc 0 ℓ,
      Wsig σ s u (ℓ - x) / (1 - Wsig σ s u ℓ / 2) * (1 + Wsig σ s u x / 2) ≤ G (r + x) ∧
      Wsig σ s u x / (1 - Wsig σ s u ℓ / 2) * (1 + Wsig σ s u (ℓ - x) / 2) ≤ F (r + x) := by
  have hs := h.hs
  have hu := h.hu
  set w := Wsig σ s u ℓ with hwdef
  have hw0 : 0 ≤ w := wsig_nonneg h.σ0 hs hu h.hℓ
  have hw2 : w ≠ 2 := by intro h; linarith
  -- the bounds at every multiplier `m_n`
  have hall : ∀ n : ℕ, ∀ v ∈ Icc 0 ℓ,
      mseq w n * Wsig σ s u v ≤ F (r + v) ∧ mseq w n * Wsig σ s u (ℓ - v) ≤ G (r + v) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have := h.nn (r + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simpa [mseq] using this
    | succ n ih =>
      intro v hv
      obtain ⟨hm0, hmw⟩ := mseq_bounds hw0 hw n
      have hst := arms_step h hm0 (by rw [← hwdef]; exact hmw) ih v hv
      have hW1 : 0 ≤ Wsig σ s u v := wsig_nonneg h.σ0 hs hu hv.1
      have hW2 : 0 ≤ Wsig σ s u (ℓ - v) := wsig_nonneg h.σ0 hs hu (by linarith [hv.2])
      have e1 : r + v - r = v := by ring
      simp only [lowG, lowF, e1] at hst
      rw [mseq_succ hw2]
      constructor
      · have : (1 + mseq w n * w / 2) * Wsig σ s u v ≤
            Wsig σ s u v * (1 + mseq w n * (w + Wsig σ s u (ℓ - v)) / 2) := by
          nlinarith [mul_nonneg hm0 (mul_nonneg hW1 hW2)]
        exact this.trans hst.2
      · have : (1 + mseq w n * w / 2) * Wsig σ s u (ℓ - v) ≤
            Wsig σ s u (ℓ - v) * (1 + mseq w n * (w + Wsig σ s u v) / 2) := by
          nlinarith [mul_nonneg hm0 (mul_nonneg hW1 hW2)]
        exact this.trans hst.1
  -- the conclusions of the step at every `m_n`, and the limit
  have hstep : ∀ n : ℕ, ∀ x ∈ Icc 0 ℓ,
      Wsig σ s u (ℓ - x) * (1 + mseq w n * (w + Wsig σ s u x) / 2) ≤ G (r + x) ∧
      Wsig σ s u x * (1 + mseq w n * (w + Wsig σ s u (ℓ - x)) / 2) ≤ F (r + x) := by
    intro n x hx
    obtain ⟨hm0, hmw⟩ := mseq_bounds hw0 hw n
    have hst := arms_step h hm0 (by rw [← hwdef]; exact hmw) (hall n) x hx
    have e1 : r + x - r = x := by ring
    simp only [lowG, lowF, e1] at hst
    exact hst
  intro x hx
  have hd : 1 - w / 2 ≠ 0 := by intro h; linarith
  have ht := tendsto_mseq hw0 hw
  have tG : Tendsto (fun n => Wsig σ s u (ℓ - x) * (1 + mseq w n * (w + Wsig σ s u x) / 2))
      atTop (𝓝 (Wsig σ s u (ℓ - x) * (1 + 1 / (1 - w / 2) * (w + Wsig σ s u x) / 2))) :=
    (((ht.mul_const _).div_const 2).const_add 1).const_mul _
  have tF : Tendsto (fun n => Wsig σ s u x * (1 + mseq w n * (w + Wsig σ s u (ℓ - x)) / 2))
      atTop (𝓝 (Wsig σ s u x * (1 + 1 / (1 - w / 2) * (w + Wsig σ s u (ℓ - x)) / 2))) :=
    (((ht.mul_const _).div_const 2).const_add 1).const_mul _
  have lG := le_of_tendsto' tG fun n => (hstep n x hx).1
  have lF := le_of_tendsto' tF fun n => (hstep n x hx).2
  have eG : Wsig σ s u (ℓ - x) / (1 - w / 2) * (1 + Wsig σ s u x / 2) =
      Wsig σ s u (ℓ - x) * (1 + 1 / (1 - w / 2) * (w + Wsig σ s u x) / 2) := by
    field_simp; ring
  have eF : Wsig σ s u x / (1 - w / 2) * (1 + Wsig σ s u (ℓ - x) / 2) =
      Wsig σ s u x * (1 + 1 / (1 - w / 2) * (w + Wsig σ s u (ℓ - x)) / 2) := by
    field_simp; ring
  exact ⟨eG ▸ lG, eF ▸ lF⟩

/-- **Lemma 19.5.6**, the reinforced form (19.13) for `W = Z`: `P2086.Lem1956fb`. -/
theorem lem1956fb : P2086.Lem1956fb := by
  intro F G r ℓ s u hs hu hℓ hF hG hnn hdF hdG hZ x hx
  have h : ArmHyp F G r ℓ s u 1 := ⟨hs, hu, hℓ, zero_le_one, le_rfl, hF, hG, hnn, hdF, hdG⟩
  have := arms_reinforced h (by simpa [Wsig] using hZ) x hx
  simpa [Wsig] using this

end AngledSofa.Obtuse.PatternI.S1957
