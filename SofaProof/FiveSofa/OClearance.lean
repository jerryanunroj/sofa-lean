import SofaProof.FiveSofa.SigmaFields

/-!
# Clearance of the niche boundary for `0 < θ < π` (Lemmas 8.5.2 and 8.5.3, Theorem 13.5.4)

`OSetup θ φ ψ f` is the standing hypothesis for a five-phase arm on the whole range
`0 < θ < π`, for either order of the two interior cuts (Definition 13.5.1):

* `f` is continuous and solves the arm equation `f' = (g + c f)/s - ρ_α` off the three breaks,
  with the density table `ρ_α = 0, G, (1 + G)/2, 1/2` of a balanced datum
  (Definition 13.3.1 read through `ρ_α(t) = ρ_β(θ - t)`; Lemma 13.5.2) (`rhoT`);
* the matching equation `q(φ) = E_B(θ - ψ)` of the specification;
* (P1): `F` increases strictly on `[φ, θ - φ]`, equivalently `G` decreases strictly there;
* (P0): `φ + 2 L ≤ π` with `L = θ - ψ - φ`;
* `F(φ) > 0` (Lemma 16.1.1, `u > 0`; `obtuse_signs`, `gerver_signs`).

The proofs are those of `Clearance.lean` (the acute case, Section 10.6), adapted to the
obtuse range.  Only the facts that the paper derives on the core `[φ, θ - φ]` and on the phase
table are used, never the global monotonicity of Lemma 10.6.1.  We work with the `α`-wall,
the mirror image of the paper's `β`-wall statements.

* `avalEB_ge_all`, `avalQ_ge`: Lemma 8.5.2 (i), (ii) (mirrored);
* `not_inWedge_of_sep`: Lemma 8.5.3, under its hypotheses on phase I;
* `not_inWedge_EB`, `not_inWedge_Q`: (N2) for the `B`-tail and the core;
* `clearD`, `clearQ`: the corresponding fields of `SigmaData`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory Filter Topology FivePhase

/-- The density `ρ_α` of a five-phase balanced datum, for either order of the cuts. -/
def rhoT (θ φ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ φ then 0
  else if t ≤ θ - ψ then Ga θ f t
  else if t ≤ θ - φ then (1 + Ga θ f t) / 2
  else 1 / 2

/-- **Projection onto a separating wall** (the last step of Lemma 8.5.3), for `0 < θ < π`.
Adapted from `inWedge_sep` in `Frame.lean`, which is stated for `θ < π / 2`. -/
theorem inWedge_sep' {θ : ℝ} {f : ℝ → ℝ} (h0 : 0 < θ) (hπ : θ < π) {t t' x y : ℝ}
    (ht : t ∈ Icc 0 θ) (ht' : t' ∈ Icc t θ) (hw : InWedge θ f t x y) :
    (x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t') < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  obtain ⟨ha, hb⟩ := hw
  have e1 := aval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  have e2 := bval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  rw [aval_Q_self hs.ne'] at e1
  rw [bval_Q_self] at e2
  set A := (x - Q1 θ f t) * sin (θ - t) + (y - Q2 θ f t) * cos (θ - t)
  set B := -((x - Q1 θ f t) * sin t) + (y - Q2 θ f t) * cos t
  have hA : A < 0 := by linarith
  have hB : B < 0 := by linarith
  have key : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) =
      sin (θ - t' + t) * A + sin (t' - t) * B := by
    have i1 := trig_sep₁ θ (θ - t') (t' - t)
    have i2 := trig_sep₂ θ (θ - t') (t' - t)
    rw [show θ - (t' - t) = θ - t' + t by ring, show θ - t' + (t' - t) = θ - t by ring,
      show θ - (θ - t) = t by ring] at i1 i2
    simp only [A, B]
    linear_combination (-(x - Q1 θ f t)) * i1 - (y - Q2 θ f t) * i2
  have hl : 0 ≤ sin (θ - t' + t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht'.2, ht.1]) (by linarith [ht'.1, ht.2])
  rcases eq_or_lt_of_le ht'.1 with e | e
  · rw [← e]; exact hA
  · have hm : 0 < sin (t' - t) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht'.2, ht.1])
    have : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) < 0 := by
      rw [key]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hA.le, mul_neg_of_pos_of_neg hm hB]
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hs.le hc]

/-- The standing hypotheses of Theorem 13.5.4 used for clearance (see the module docstring). -/
structure OSetup (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop where
  h0 : 0 < θ
  hπ : θ < π
  hφ : 0 < φ
  hφψ : φ < ψ
  hψχ : ψ < θ - φ
  hf : Continuous f
  ode : ∀ t ∉ breaks θ φ ψ,
    HasDerivAt f ((f (θ - t) + cos θ * f t) / sin θ - rhoT θ φ ψ f t) t
  matching : innerCorner θ f φ = tailB θ f (θ - ψ)
  G_anti : StrictAntiOn (Ga θ f) (Icc φ (θ - φ))
  F_pos : 0 < Fa θ f φ
  P0 : φ + 2 * (θ - ψ - φ) ≤ π

namespace OSetup

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (S : OSetup θ φ ψ f)
include S

set_option linter.unusedSectionVars false

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi S.h0 S.hπ
theorem φ_lt_θψ : φ < θ - ψ := by linarith [S.hψχ]
theorem θψ_lt_θφ : θ - ψ < θ - φ := by linarith [S.hφψ]
theorem φ_lt_θφ : φ < θ - φ := by linarith [S.hψχ, S.hφψ]
theorem θψ_le : θ - ψ ≤ θ := by linarith [S.hφ, S.hφψ]
theorem hL : θ - ψ - φ ≤ π / 2 := by linarith [S.P0, S.hφ]
theorem mem_T : θ - ψ ∈ Icc 0 θ := ⟨by linarith [S.φ_lt_θψ, S.hφ], S.θψ_le⟩

theorem Ga_le {x y : ℝ} (hx : x ∈ Icc φ (θ - φ)) (hy : y ∈ Icc φ (θ - φ)) (hxy : x ≤ y) :
    Ga θ f y ≤ Ga θ f x := S.G_anti.antitoneOn hx hy hxy

theorem Fa_le {x y : ℝ} (hx : x ∈ Icc φ (θ - φ)) (hy : y ∈ Icc φ (θ - φ)) (hxy : x ≤ y) :
    Fa θ f x ≤ Fa θ f y := by
  have h := S.Ga_le (x := θ - y) (y := θ - x) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  rwa [Ga_eq, Ga_eq, sub_sub_cancel, sub_sub_cancel] at h

theorem Fa_pos {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : 0 < Fa θ f x :=
  S.F_pos.trans_le (S.Fa_le ⟨le_rfl, S.φ_lt_θφ.le⟩ hx hx.1)

theorem Ga_pos {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : 0 < Ga θ f x := by
  rw [Ga_eq]; exact S.Fa_pos ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-! ### The density -/

theorem rhoT_of_mid {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) : rhoT θ φ ψ f t = Ga θ f t := by
  rw [rhoT, if_neg (not_le.mpr h₁), if_pos h₂]

theorem rhoT_of_IV {t : ℝ} (h₁ : θ - ψ < t) (h₂ : t ≤ θ - φ) :
    rhoT θ φ ψ f t = (1 + Ga θ f t) / 2 := by
  rw [rhoT, if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr h₁), if_pos h₂]

theorem rhoT_of_V {t : ℝ} (h : θ - φ < t) : rhoT θ φ ψ f t = 1 / 2 := by
  rw [rhoT, if_neg (by linarith [S.φ_lt_θφ]), if_neg (by linarith [S.θψ_lt_θφ]), if_neg (not_le.mpr h)]

theorem measurable_rhoT : Measurable (rhoT θ φ ψ f) := by
  have hG : Measurable (Ga θ f) := (continuous_Ga S.hf).measurable
  unfold rhoT
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic hG ?_
  exact Measurable.ite measurableSet_Iic ((hG.const_add 1).div_const 2) measurable_const

theorem abs_rhoT_le (t : ℝ) : |rhoT θ φ ψ f t| ≤ |Ga θ f t| + 1 := by
  unfold rhoT
  split_ifs
  · simp only [abs_zero]; positivity
  · linarith
  · rw [abs_div, abs_two]
    have := abs_add_le 1 (Ga θ f t)
    rw [abs_one] at this
    have := abs_nonneg (Ga θ f t)
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (Ga θ f t)]

theorem intervalIntegrable_rhoT (a b : ℝ) : IntervalIntegrable (rhoT θ φ ψ f) volume a b := by
  have hG := continuous_Ga (θ := θ) S.hf
  refine IntervalIntegrable.mono_fun (f := fun t => |Ga θ f t| + 1)
    (Continuous.intervalIntegrable (by fun_prop) a b) S.measurable_rhoT.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |Ga θ f t| + 1)]
  exact S.abs_rhoT_le t

theorem intervalIntegrable_one_sub_rhoT_mul {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun x => (1 - rhoT θ φ ψ f x) * k x) volume a b :=
  (intervalIntegrable_const.sub (S.intervalIntegrable_rhoT a b)).mul_continuousOn
    hk.continuousOn

/-! ### Kinematics (Lemma 13.2.4, adapted from `Curves.lean`) -/

theorem hasDerivAt_Ca1 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca1 θ f) (-(rhoT θ φ ψ f t * cos (θ - t))) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y1 (θ := θ) S.hf t).add
    ((S.ode t ht).mul ((hasDerivAt_cos (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hcos : cos t = cos θ * cos (θ - t) + sin θ * sin (θ - t) := by
    rw [← cos_sub, sub_sub_cancel]
  rw [hcos]
  field_simp
  ring

theorem hasDerivAt_Ca2 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca2 θ f) (rhoT θ φ ψ f t * sin (θ - t)) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y2 (θ := θ) S.hf t).sub
    ((S.ode t ht).mul ((hasDerivAt_sin (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hsin : sin t = sin θ * cos (θ - t) - cos θ * sin (θ - t) := by
    rw [← sin_sub, sub_sub_cancel]
  rw [hsin]
  field_simp
  ring

theorem hasDerivAt_EB1 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (EB1 θ f) ((1 - rhoT θ φ ψ f t) * cos (θ - t)) t := by
  have h := (S.hasDerivAt_Ca1 ht).sub ((hasDerivAt_sin (θ - t)).comp_const_sub θ t)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_EB2 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (EB2 θ f) ((rhoT θ φ ψ f t - 1) * sin (θ - t)) t := by
  have h := (S.hasDerivAt_Ca2 ht).sub ((hasDerivAt_cos (θ - t)).comp_const_sub θ t)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_avalEB (t : ℝ) {x : ℝ} (hx : x ∉ breaks θ φ ψ) :
    HasDerivAt (fun x => aval θ f t (EB1 θ f x) (EB2 θ f x))
      ((1 - rhoT θ φ ψ f x) * sin (x - t)) x := by
  refine (hasDerivAt_aval_along t (S.hasDerivAt_EB1 hx) (S.hasDerivAt_EB2 hx)).congr_deriv ?_
  have e : sin (x - t) = sin (θ - t) * cos (θ - x) - cos (θ - t) * sin (θ - x) := by
    rw [← sin_sub]; ring_nf
  rw [e]
  ring

theorem hasDerivAt_avalQ (t x : ℝ) :
    HasDerivAt (fun x => aval θ f t (Q1 θ f x) (Q2 θ f x))
      (Ga θ f x * sin (t - x) - Fa θ f x * sin (θ - t + x)) x := by
  refine (hasDerivAt_aval_along t (hasDerivAt_Q1 S.hs.ne' S.hf x)
    (hasDerivAt_Q2 S.hs.ne' S.hf x)).congr_deriv ?_
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  have e' : sin (θ - t + x) = sin x * cos (θ - t) + cos x * sin (θ - t) := by
    rw [← sin_add]; ring_nf
  rw [e, e']
  ring

theorem continuous_avalEB (t : ℝ) :
    Continuous (fun x => aval θ f t (EB1 θ f x) (EB2 θ f x)) :=
  continuous_aval_along t (continuous_EB1 S.hf) (continuous_EB2 S.hf)

theorem continuous_avalQ (t : ℝ) :
    Continuous (fun x => aval θ f t (Q1 θ f x) (Q2 θ f x)) :=
  continuous_aval_along t (continuous_Q1 S.hf) (continuous_Q2 S.hf)

theorem avalEB_le (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ (1 - rhoT θ φ ψ f x) * sin (x - t)) :
    aval θ f t (EB1 θ f a) (EB2 θ f a) ≤ aval θ f t (EB1 θ f b) (EB2 θ f b) :=
  le_of_deriv_off (h := fun x => aval θ f t (EB1 θ f x) (EB2 θ f x)) (breaks_countable θ φ ψ)
    (S.continuous_avalEB t) (fun x hx => S.hasDerivAt_avalEB t hx) hab
    (S.intervalIntegrable_one_sub_rhoT_mul (by fun_prop) a b) hpos

theorem avalEB_ge (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hneg : ∀ x ∈ Icc a b, (1 - rhoT θ φ ψ f x) * sin (x - t) ≤ 0) :
    aval θ f t (EB1 θ f b) (EB2 θ f b) ≤ aval θ f t (EB1 θ f a) (EB2 θ f a) := by
  have := le_of_deriv_off (h := fun x => -aval θ f t (EB1 θ f x) (EB2 θ f x))
    (breaks_countable θ φ ψ) (S.continuous_avalEB t).neg
    (fun x hx => (S.hasDerivAt_avalEB t hx).neg) hab
    ((S.intervalIntegrable_one_sub_rhoT_mul (k := fun x => sin (x - t)) (by fun_prop) a b).neg)
    fun x hx => neg_nonneg.mpr (hneg x hx)
  linarith

/-! ### The matching equation and its moments (adapted from `Clearance.lean`) -/

theorem match1 : Q1 θ f φ = EB1 θ f (θ - ψ) := match1_of S.matching
theorem match2 : Q2 θ f φ = EB2 θ f (θ - ψ) := match2_of S.matching

theorem aval_EB_of_Q (t x : ℝ) : aval θ f t (EB1 θ f x) (EB2 θ f x) =
    aval θ f t (Q1 θ f x) (Q2 θ f x) - (f x - tan (θ / 2)) * sin (t - x) := by
  have h1 := innerCorner_sub_tailB_fst S.hs.ne' f x
  have h2 := innerCorner_sub_tailB_snd S.hs.ne' f x
  rw [innerCorner_fst, tailB_fst] at h1
  rw [innerCorner_snd, tailB_snd] at h2
  have e1 : EB1 θ f x = Q1 θ f x + (f x - tan (θ / 2)) * cos (θ - x) := by
    simp only [Q1, EB1, Ca1, Y1]; linarith
  have e2 : EB2 θ f x = Q2 θ f x - (f x - tan (θ / 2)) * sin (θ - x) := by
    simp only [Q2, EB2, Ca2, Y2]; linarith
  rw [aval_sub θ f t _ _ (Q1 θ f x) (Q2 θ f x), e1, e2]
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [e]; ring

theorem integral_tail {a b : ℝ} (ha : φ ≤ a) (hab : a ≤ b) (hb : b ≤ θ - ψ) (t : ℝ) :
    ∫ r in a..b, (1 - Ga θ f r) * sin (r - t) =
      aval θ f t (EB1 θ f b) (EB2 θ f b) - aval θ f t (EB1 θ f a) (EB2 θ f a) := by
  have hG := continuous_Ga (θ := θ) S.hf
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (S.continuous_avalEB t).continuousOn (fun x hx => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hx' : x ∉ breaks θ φ ψ := by
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(by linarith [hx.1] : φ < x).ne', (by linarith [hx.2] : x < θ - ψ).ne,
      (by linarith [hx.2, S.θψ_lt_θφ] : x < θ - φ).ne⟩
  have := S.hasDerivAt_avalEB t hx'
  rwa [S.rhoT_of_mid (by linarith [hx.1]) (by linarith [hx.2])] at this

theorem integral_tail_eq (t : ℝ) :
    ∫ r in φ..θ - ψ, (1 - Ga θ f r) * sin (r - t) = (f φ - tan (θ / 2)) * sin (t - φ) := by
  rw [S.integral_tail le_rfl S.φ_lt_θψ.le le_rfl t, ← S.match1, ← S.match2, S.aval_EB_of_Q]
  ring

theorem momentI_eq : ∫ r in φ..θ - ψ, (1 - Ga θ f r) * sin (r - φ) = 0 := by
  rw [S.integral_tail_eq]; simp

theorem momentR_eq :
    ∫ r in φ..θ - ψ, (1 - Ga θ f r) * cos (r - φ) = -(f φ - tan (θ / 2)) := by
  calc ∫ r in φ..θ - ψ, (1 - Ga θ f r) * cos (r - φ)
      = ∫ r in φ..θ - ψ, (1 - Ga θ f r) * sin (r - (φ - π / 2)) :=
        intervalIntegral.integral_congr fun r _ => by
          rw [show r - (φ - π / 2) = (r - φ) + π / 2 by ring, sin_add_pi_div_two]
    _ = (f φ - tan (θ / 2)) * sin (φ - π / 2 - φ) := S.integral_tail_eq _
    _ = -(f φ - tan (θ / 2)) := by
        rw [show φ - π / 2 - φ = -(π / 2) by ring, sin_neg, sin_pi_div_two]; ring

theorem mem_core_of {r : ℝ} (hr : r ∈ Icc φ (θ - ψ)) : r ∈ Icc φ (θ - φ) :=
  ⟨hr.1, hr.2.trans S.θψ_lt_θφ.le⟩

theorem sin_pos_mid {r : ℝ} (h1 : φ < r) (h2 : r ≤ θ - ψ) : 0 < sin (r - φ) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [S.hL, pi_pos])

/-- `G(φ) > 1` (Lemma 8.5.2, contact signs). -/
theorem one_lt_Ga_phi : 1 < Ga θ f φ := by
  by_contra hle
  push Not at hle
  have hG := continuous_Ga (θ := θ) S.hf
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun r => (1 - Ga θ f r) * sin (r - φ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun r hr => mul_pos (by
      linarith [S.G_anti ⟨le_rfl, S.φ_lt_θφ.le⟩ (S.mem_core_of ⟨hr.1.le, hr.2.le⟩) hr.1])
      (S.sin_pos_mid hr.1 hr.2.le)) S.φ_lt_θψ
  linarith [S.momentI_eq]

/-- `F(ψ) = G(θ - ψ) < 1` (Lemma 8.5.2, contact signs). -/
theorem Ga_T_lt_one : Ga θ f (θ - ψ) < 1 := by
  by_contra hle
  push Not at hle
  have hG := continuous_Ga (θ := θ) S.hf
  have hT : θ - ψ ∈ Icc φ (θ - φ) := ⟨S.φ_lt_θψ.le, S.θψ_lt_θφ.le⟩
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun r => -((1 - Ga θ f r) * sin (r - φ)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (by
        linarith [S.G_anti (S.mem_core_of ⟨hr.1.le, hr.2.le⟩) hT hr.2])
      (S.sin_pos_mid hr.1 hr.2.le))) S.φ_lt_θψ
  rw [intervalIntegral.integral_neg] at this
  linarith [S.momentI_eq]

theorem rhoT_le_one {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : rhoT θ φ ψ f x ≤ 1 := by
  have hT : θ - ψ ∈ Icc φ (θ - φ) := ⟨S.φ_lt_θψ.le, S.θψ_lt_θφ.le⟩
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e, S.rhoT_of_mid S.φ_lt_θψ le_rfl]; exact S.Ga_T_lt_one.le
  rcases le_or_gt x (θ - φ) with h | h
  · rw [S.rhoT_of_IV e h]
    have := S.Ga_le hT ⟨by linarith [S.φ_lt_θψ], h⟩ e.le
    linarith [S.Ga_T_lt_one]
  · rw [S.rhoT_of_V h]; norm_num

theorem exists_zero : ∃ z ∈ Ioo φ (θ - ψ), Ga θ f z = 1 := by
  have hc : Continuous (fun r => 1 - Ga θ f r) := continuous_const.sub (continuous_Ga S.hf)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (f := fun r => 1 - Ga θ f r) S.φ_lt_θψ.le
    hc.continuousOn (show (0 : ℝ) ∈ Icc (1 - Ga θ f φ) (1 - Ga θ f (θ - ψ)) from
      ⟨by linarith [S.one_lt_Ga_phi], by linarith [S.Ga_T_lt_one]⟩)
  have hz0 : 1 - Ga θ f z = 0 := hz0
  refine ⟨z, ⟨?_, ?_⟩, by linarith⟩
  · rcases eq_or_lt_of_le hz.1 with e | e
    · rw [← e] at hz0; linarith [S.one_lt_Ga_phi]
    · exact e
  · rcases eq_or_lt_of_le hz.2 with e | e
    · rw [e] at hz0; linarith [S.Ga_T_lt_one]
    · exact e

/-! ### Lemma 8.5.2 (mirrored) -/

/-- The `α`-wall at `t ∈ [φ, θ - ψ]` clears `q(φ)`. -/
theorem avalQφ_ge {t : ℝ} (ht : t ∈ Icc φ (θ - ψ)) :
    -1 ≤ aval θ f t (Q1 θ f φ) (Q2 θ f φ) := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hI := S.integral_tail ht.1 ht.2 le_rfl t
  rw [aval_EB_self, ← S.match1, ← S.match2] at hI
  suffices h : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - t) by linarith
  obtain ⟨z, hz, hz1⟩ := S.exists_zero
  have hzc : z ∈ Icc φ (θ - φ) := S.mem_core_of ⟨hz.1.le, hz.2.le⟩
  have hsgn_ge : ∀ r ∈ Icc φ (θ - ψ), z ≤ r → 0 ≤ 1 - Ga θ f r := fun r hr hzr => by
    linarith [S.Ga_le hzc (S.mem_core_of hr) hzr]
  have hsgn_le : ∀ r ∈ Icc φ (θ - ψ), r ≤ z → 1 - Ga θ f r ≤ 0 := fun r hr hrz => by
    linarith [S.Ga_le (S.mem_core_of hr) hzc hrz]
  have hπ : θ - ψ - φ < π := by linarith [S.hL, pi_pos]
  rcases le_total z t with hzt | htz
  · refine intervalIntegral.integral_nonneg ht.2 fun r hr => mul_nonneg
      (hsgn_ge r ⟨ht.1.trans hr.1, hr.2⟩ (hzt.trans hr.1))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2, ht.1]))
  have hint : ∀ c : ℝ, IntervalIntegrable (fun r => (1 - Ga θ f r) * sin (r - c)) volume
      t (θ - ψ) := fun c => Continuous.intervalIntegrable (by fun_prop) _ _
  have key : sin (z - φ) * ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - t) =
      sin (z - t) * (∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - φ)) +
        sin (t - φ) * ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - z) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hint φ).const_mul _) ((hint z).const_mul _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show sin (z - φ) * ((1 - Ga θ f r) * sin (r - t)) =
      sin (z - t) * ((1 - Ga θ f r) * sin (r - φ)) + sin (t - φ) * ((1 - Ga θ f r) * sin (r - z))
    linear_combination (1 - Ga θ f r) * trig_clear r t z φ
  have hJ : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - φ) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun r => (1 - Ga θ f r) * sin (r - φ)) (a := φ) (b := t) (c := θ - ψ)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint φ)
    rw [S.momentI_eq] at hsplit
    have : 0 ≤ ∫ r in φ..t, -((1 - Ga θ f r) * sin (r - φ)) :=
      intervalIntegral.integral_nonneg ht.1 fun r hr => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg
        (hsgn_le r ⟨hr.1, hr.2.trans ht.2⟩ (hr.2.trans htz))
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2, ht.2, hπ])))
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hK : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - z) := by
    refine intervalIntegral.integral_nonneg ht.2 fun r hr => ?_
    have hr' : r ∈ Icc φ (θ - ψ) := ⟨ht.1.trans hr.1, hr.2⟩
    rcases le_total z r with hzr | hrz
    · exact mul_nonneg (hsgn_ge r hr' hzr)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hr.2, hz.1]))
    · exact mul_nonneg_of_nonpos_of_nonpos (hsgn_le r hr' hrz)
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hr.1, ht.1, hz.2]))
  have h1 : 0 < sin (z - φ) := sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2])
  have h2 : 0 ≤ sin (z - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [ht.1, hz.2])
  have h3 : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
    (by linarith [ht.2])
  have : 0 ≤ sin (z - φ) * ∫ r in t..θ - ψ, (1 - Ga θ f r) * sin (r - t) := by
    rw [key]; exact add_nonneg (mul_nonneg h2 hJ) (mul_nonneg h3 hK)
  exact (mul_nonneg_iff_of_pos_left h1).mp this

/-- The adjacent tail after `t`. -/
theorem avalEB_ge_late {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    -1 ≤ aval θ f t (EB1 θ f x) (EB2 θ f x) := by
  rcases le_total t x with htx | hxt
  · have := S.avalEB_le t htx fun r hr => mul_nonneg
      (by linarith [S.rhoT_le_one ⟨ht.1.trans hr.1, hr.2.trans hx.2⟩])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
        (by linarith [hr.2, hx.2, ht.1, S.mem_T.1, S.hπ]))
    rw [aval_EB_self] at this; exact this
  · have := S.avalEB_ge t hxt fun r hr => mul_nonpos_of_nonneg_of_nonpos
      (by linarith [S.rhoT_le_one ⟨hx.1.trans hr.1, hr.2.trans ht.2⟩])
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2])
        (by linarith [hr.1, hx.1, ht.2, S.mem_T.1, S.hπ]))
    rw [aval_EB_self] at this; exact this

theorem avalQφ_ge_all {t : ℝ} (ht : t ∈ Icc φ θ) :
    -1 ≤ aval θ f t (Q1 θ f φ) (Q2 θ f φ) := by
  rcases le_total t (θ - ψ) with h | h
  · exact S.avalQφ_ge ⟨ht.1, h⟩
  · rw [S.match1, S.match2]
    exact S.avalEB_ge_late ⟨h, ht.2⟩ ⟨le_rfl, S.θψ_le⟩

/-- **Lemma 8.5.2 (i), mirrored**: for `t ∈ [φ, θ]` the `α`-wall at `t` clears the tail
`E_B|[θ - ψ, θ]`. -/
theorem avalEB_ge_all {t : ℝ} (ht : t ∈ Icc φ θ) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    -1 ≤ aval θ f t (EB1 θ f x) (EB2 θ f x) := by
  rcases le_total (θ - ψ) t with h | h
  · exact S.avalEB_ge_late ⟨h, ht.2⟩ hx
  · have := S.avalEB_le t hx.1 fun r hr => mul_nonneg
      (by linarith [S.rhoT_le_one ⟨hr.1, hr.2.trans hx.2⟩])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
        (by linarith [hr.2, hx.2, ht.1, S.hφ, S.hπ]))
    rw [← S.match1, ← S.match2] at this
    linarith [S.avalQφ_ge_all ht]

/-- The core end `q(θ - φ)` against the walls after it: `A_{q(χ)}(t) = A_{E_B(χ)}(t) +
s F(χ) sin (t - χ)` (Lemma 13.2.4). -/
theorem avalQχ_ge {t : ℝ} (ht : t ∈ Icc (θ - φ) θ) :
    -1 ≤ aval θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) := by
  have h := S.aval_EB_of_Q t (θ - φ)
  have hE := S.avalEB_ge_all ⟨S.φ_lt_θφ.le.trans ht.1, ht.2⟩ ⟨S.θψ_lt_θφ.le, by linarith [S.hφ]⟩
  have hF : 0 ≤ f (θ - φ) - tan (θ / 2) := by
    have := S.Fa_pos ⟨S.φ_lt_θφ.le, le_rfl⟩
    rw [Fa] at this
    have := (div_pos_iff_of_pos_right S.hs).mp this
    linarith
  have hsn : 0 ≤ sin (t - (θ - φ)) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, S.hφ, S.hπ, S.φ_lt_θφ])
  nlinarith

/-- The derivative of `x ↦ A_{q(x)}(t)` changes sign at most once on the core, from positive to
negative (the core step of Lemma 8.5.2 (ii)). -/
theorem avalQ_sign_once {t : ℝ} (ht : t ∈ Icc φ θ) {b : ℝ} (hb : b ≤ θ - φ) (hbt : b ≤ t) :
    ∀ y z, y ∈ Ioo φ b → z ∈ Ioo φ b → y ≤ z →
      Ga θ f y * sin (t - y) - Fa θ f y * sin (θ - t + y) ≤ 0 →
      Ga θ f z * sin (t - z) - Fa θ f z * sin (θ - t + z) ≤ 0 := by
  intro y z hy hz hyz hneg
  have hy' : y ∈ Icc φ (θ - φ) := ⟨hy.1.le, hy.2.le.trans hb⟩
  have hz' : z ∈ Icc φ (θ - φ) := ⟨hz.1.le, hz.2.le.trans hb⟩
  have hGz := S.Ga_le hy' hz' hyz
  have hFz := S.Fa_le hy' hz' hyz
  have hG0 := S.Ga_pos hy'
  have hF0 := S.Fa_pos hy'
  have hsz : 0 ≤ sin (t - z) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.2]) (by linarith [hz.1, S.hφ, ht.2, S.hπ])
  have hpy : 0 < sin (θ - t + y) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1, S.hφ, ht.2]) (by linarith [hy.2, hbt, S.hπ])
  have hpz : 0 ≤ sin (θ - t + z) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.1, S.hφ, ht.2]) (by linarith [hz.2, hbt, S.hπ])
  have hid := trig_sep₁ θ (z - y) (t - z)
  rw [show θ - (t - z) = θ - t + z by ring, show z - y + (t - z) = t - y by ring,
    show θ - (t - y) = θ - t + y by ring] at hid
  have hszy : 0 ≤ sin (z - y) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hz.2, hbt, hy.1, S.hφ, ht.2, S.hπ])
  have hcross : sin (t - z) * sin (θ - t + y) ≤ sin (t - y) * sin (θ - t + z) := by
    nlinarith [mul_nonneg S.hs.le hszy]
  have step1 : Ga θ f z * (sin (t - z) * sin (θ - t + y)) ≤
      Ga θ f y * (sin (t - y) * sin (θ - t + z)) :=
    (mul_le_mul_of_nonneg_right hGz (mul_nonneg hsz hpy.le)).trans
      (mul_le_mul_of_nonneg_left hcross hG0.le)
  have step2 : Ga θ f y * sin (t - y) * sin (θ - t + z) ≤
      Fa θ f y * sin (θ - t + y) * sin (θ - t + z) :=
    mul_le_mul_of_nonneg_right (by linarith) hpz
  have step3 : Fa θ f y * sin (θ - t + y) * sin (θ - t + z) ≤
      Fa θ f z * sin (θ - t + z) * sin (θ - t + y) := by
    have := mul_le_mul_of_nonneg_right hFz (mul_nonneg hpy.le hpz)
    linarith
  have : (Ga θ f z * sin (t - z) - Fa θ f z * sin (θ - t + z)) * sin (θ - t + y) ≤ 0 := by
    nlinarith
  by_contra hpos
  push Not at hpos
  nlinarith [mul_pos hpos hpy]

/-- **Lemma 8.5.2 (ii), mirrored**: for `t ∈ [φ, θ]` the `α`-wall at `t` clears the core
`q|[φ, min t (θ - φ)]`. -/
theorem avalQ_ge {t : ℝ} (ht : t ∈ Icc φ θ) {x : ℝ} (hx : x ∈ Icc φ (min t (θ - φ))) :
    -1 ≤ aval θ f t (Q1 θ f x) (Q2 θ f x) := by
  set b := min t (θ - φ)
  have hb : b ≤ θ - φ := min_le_right _ _
  have hmin := min_le_of_sign_once (h := fun x => aval θ f t (Q1 θ f x) (Q2 θ f x))
    (h' := fun y => Ga θ f y * sin (t - y) - Fa θ f y * sin (θ - t + y))
    (S.continuous_avalQ t).continuousOn (fun y _ => S.hasDerivAt_avalQ t y)
    (S.avalQ_sign_once ht hb (min_le_left _ _)) hx
  refine (le_min (S.avalQφ_ge_all ht) ?_).trans hmin
  rcases le_total t (θ - φ) with h | h
  · rw [show b = t from min_eq_left h, aval_Q_self S.hs.ne']
  · rw [show b = θ - φ from min_eq_right h]
    exact S.avalQχ_ge ⟨h, ht.2⟩

/-! ### Lemma 8.5.3 -/

/-- `f(φ) - τ ≤ (G(φ) - 1) sin L`, from the moment (R) (Lemma 8.5.2, contact signs). -/
theorem f_phi_le : f φ - tan (θ / 2) ≤ (Ga θ f φ - 1) * sin (θ - ψ - φ) := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hmono : ∫ r in φ..θ - ψ, (1 - Ga θ f φ) * cos (r - φ) ≤
      ∫ r in φ..θ - ψ, (1 - Ga θ f r) * cos (r - φ) :=
    intervalIntegral.integral_mono_on S.φ_lt_θψ.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => by
        have := S.Ga_le ⟨le_rfl, S.φ_lt_θφ.le⟩ (S.mem_core_of hr) hr.1
        have : 0 ≤ cos (r - φ) := cos_nonneg_of_mem_Icc
          ⟨by linarith [hr.1, pi_pos], by linarith [hr.2, S.hL]⟩
        nlinarith
  rw [S.momentR_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => cos x) φ, integral_cos, sub_self,
    sin_zero, sub_zero] at hmono
  linarith

/-- **Lemma 8.5.3**: under its hypotheses on phase I, for `t ∈ [0, φ]` the corner `q(t)` lies
behind the line through `q(φ) = E_B(θ - ψ)` with normal `u_α(θ - ψ)`. -/
theorem avalQ_le_sep (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {t : ℝ} (ht : t ∈ Icc 0 φ) :
    aval θ f (θ - ψ) (Q1 θ f t) (Q2 θ f t) ≤ -1 := by
  have hm : MonotoneOn (fun x => aval θ f (θ - ψ) (Q1 θ f x) (Q2 θ f x)) (Icc 0 φ) := by
    refine monotoneOn_Icc_of_deriv (S.continuous_avalQ _).continuousOn
      (fun x _ => S.hasDerivAt_avalQ _ x) fun x hx => ?_
    rw [show θ - (θ - ψ) + x = ψ + x by ring]
    have hG1 := S.one_lt_Ga_phi
    set L := θ - ψ - φ
    have hL0 : 0 ≤ L := by linarith [S.φ_lt_θψ]
    -- the angle `θ - ψ - x` lies in `[L, π - L]`
    have hsL : sin L ≤ sin (θ - ψ - x) := by
      rcases le_total (θ - ψ - x) (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [S.hL, pi_pos]) h
          (by linarith [hx.2])
      · rw [← sin_pi_sub (θ - ψ - x)]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [S.hL, pi_pos]) (by linarith)
          (by linarith [hx.1, S.P0])
    have hsL0 : 0 ≤ sin L :=
      sin_nonneg_of_nonneg_of_le_pi hL0 (by linarith [S.hL, pi_pos])
    have hs3 : 0 ≤ sin (ψ + x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, S.hφψ, S.hφ])
        (by linarith [hx.2, S.hψχ, S.hπ])
    have hkey := S.f_phi_le
    have hFφ : f φ - tan (θ / 2) = sin θ * Fa θ f φ := by
      rw [Fa]; field_simp [S.hs.ne']
    have hx' : x ∈ Icc 0 φ := ⟨hx.1.le, hx.2.le⟩
    have hGx := hG x hx'
    have hFx := hF x hx'
    -- `s G(x) sin(T - x) ≥ (G(φ) - 1) sin(ψ + x) sin L ≥ s F(φ) sin(ψ + x) ≥ s F(x) sin(ψ + x)`
    have hGx0 : 0 ≤ Ga θ f x := by
      have : 0 ≤ (Ga θ f φ - 1) * sin (ψ + x) := mul_nonneg (by linarith) hs3
      have := this.trans hGx
      exact (mul_nonneg_iff_of_pos_left S.hs).mp this
    have a1 : sin θ * Ga θ f x * sin L ≤ sin θ * Ga θ f x * sin (θ - ψ - x) :=
      mul_le_mul_of_nonneg_left hsL (mul_nonneg S.hs.le hGx0)
    have a2 : (Ga θ f φ - 1) * sin (ψ + x) * sin L ≤ sin θ * Ga θ f x * sin L :=
      mul_le_mul_of_nonneg_right hGx hsL0
    have a3 : sin θ * Fa θ f φ * sin (ψ + x) ≤ (Ga θ f φ - 1) * sin L * sin (ψ + x) :=
      mul_le_mul_of_nonneg_right (by linarith) hs3
    have a4 : Fa θ f x * sin (ψ + x) ≤ Fa θ f φ * sin (ψ + x) :=
      mul_le_mul_of_nonneg_right hFx hs3
    have : sin θ * (Fa θ f x * sin (ψ + x)) ≤ sin θ * (Ga θ f x * sin (θ - ψ - x)) := by
      nlinarith [mul_le_mul_of_nonneg_left a4 S.hs.le]
    have := le_of_mul_le_mul_left this S.hs
    linarith
  have := hm ht ⟨S.hφ.le, le_rfl⟩ ht.2
  simp only at this
  rw [S.match1, S.match2, aval_EB_self] at this
  exact this

theorem not_inWedge_of_sep (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {t : ℝ} (ht : t ∈ Icc 0 φ) {x y : ℝ}
    (h : -1 ≤ aval θ f (θ - ψ) x y) : ¬ InWedge θ f t x y := by
  intro hw
  have hsep := inWedge_sep' S.h0 S.hπ ⟨ht.1, ht.2.trans (by linarith [S.φ_lt_θφ, S.hφ] : φ ≤ θ)⟩
    ⟨by linarith [ht.2, S.φ_lt_θψ], S.θψ_le⟩ hw
  have e := aval_sub θ f (θ - ψ) x y (Q1 θ f t) (Q2 θ f t)
  linarith [S.avalQ_le_sep hF hG ht]

/-! ### (N2) -/

/-- **(N2) for the `B`-tail** (Theorem 13.5.4, "Avoidance of wedges"). -/
theorem not_inWedge_EB (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (θ - ψ) θ) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ InWedge θ f t (EB1 θ f x₀) (EB2 θ f x₀) := by
  rcases le_or_gt φ t with h | h
  · rintro ⟨ha, -⟩
    linarith [S.avalEB_ge_all ⟨h, ht.2⟩ hx₀]
  · exact S.not_inWedge_of_sep hF hG ⟨ht.1, h.le⟩
      (S.avalEB_ge_all ⟨S.φ_lt_θψ.le, S.θψ_le⟩ hx₀)

/-- **(N2) for the core** (Theorem 13.5.4, "Avoidance of wedges"). -/
theorem not_inWedge_Q {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ InWedge θ f t (Q1 θ f x) (Q2 θ f x) := by
  rcases le_total x t with hxt | htx
  · rintro ⟨ha, -⟩
    linarith [S.avalQ_ge ⟨hx.1.trans hxt, ht.2⟩ ⟨hx.1, le_min hxt hx.2⟩]
  · rw [inWedge_mirror S.hf, ← Q1_sub S.hs.ne' S.hf, ← Q2_sub S.hs.ne' S.hf x]
    rintro ⟨ha, -⟩
    linarith [S.avalQ_ge (t := θ - t) ⟨by linarith [hx.2], by linarith [ht.1]⟩
      (x := θ - x) ⟨by linarith [hx.2], le_min (by linarith) (by linarith [hx.1])⟩]

/-- The field `clearD` of `SigmaData`: the `D`-tail meets no wedge (mirror of the `B`-tail). -/
theorem clearD (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x) :
    ∀ x ∈ Icc 0 ψ, ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (ED1 θ f x) (ED2 θ f x) := by
  intro x hx t ht
  rw [inWedge_mirror S.hf, ED1_eq S.hf, sub_sub_cancel, ED2_eq S.hf]
  exact S.not_inWedge_EB hF hG ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The field `clearQ` of `SigmaData`. -/
theorem clearQ : ∀ x ∈ Icc (θ / 2) (θ - φ), ∀ t ∈ Icc 0 θ,
    ¬ InWedge θ f t (Q1 θ f x) (Q2 θ f x) := fun x hx t ht =>
  S.not_inWedge_Q ⟨by linarith [hx.1, S.φ_lt_θφ], hx.2⟩ ht

end OSetup

end FiveSofa

end AngledSofa
