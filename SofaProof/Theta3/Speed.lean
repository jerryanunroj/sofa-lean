import SofaProof.Theta3.Gap

/-!
# The matched speed decreases: Theorem 13.6.1(b) from Lemmas 15.2.2 and 15.2.3

This reduces `MatchedSpeedAntitone` of `Main.lean` to Lemma 15.2.2 alone (`ThreeTimeAngle`),
following the paper's proof of Theorem 13.6.1(b)–(d) but without the implicit function theorem.

* `Q3`, `J3`, `Zm`: `Q(z) = 𝖻 − d z²`, `J₃(u) = ∫₁ᵘ dw/Q(w)` and
  `Z_*(h/s) = 1 + S₁(h)/(s C₀(h) + d S₁(h))` (Lemma 15.2.1). `hasDerivAt_Zm` and `Q3_Zm`
  (`Z' = s/D²`, `Q(Z) = s²/D²`) give the meeting time (15.11), `J3_Zm`:
  `s J₃(Z_*(h/s)) = h` for `0 ≤ h ≤ θ/2`, by a change of variables.
* `trialSwitch` and `H3`: the trial switch `φ(θ, u)` and the excess time
  `H₃ = φ + s J₃(u) − θ/2`.
* `H3_neg_iff`: for `u ≥ 1` with `Q(u) > 0`, `H₃(θ, u) < 0 ↔ u < U(θ)`; `H3_Uspeed`:
  `H₃(θ, U(θ)) = 0`; `Q3_Uspeed_pos`: `Q(U) > 0`.
* `sqrt3_lt_Uspeed_θR`: the first sign of Lemma 15.2.3, `H₃(Θ(4/5), √3) < 0`, i.e.
  `U(arccos (-4/5)) > √3` (numerically `U = 1.7417…`), by the trial speed `√3`, the span
  `h > 0.652` and `S₁ ≥ 3hC₀/(3 + κ₃²h²)`.
* `ThreeTimeAngle`: Lemma 15.2.2 in integrated form (`H₃(·, u)` strictly increasing on
  `{θ ∈ I₃ | Q(u) > 0}` for `u ≥ √3`). Open obligation.
* `Uspeed_strictAntiOn`, `matchedSpeedAntitone`, `theta3_existsUnique'`: given
  `ThreeTimeAngle`, `U` is strictly decreasing on `I₃` and Theorem 13.6.1(c) holds in full.
-/

noncomputable section

namespace AngledSofa

open Real Set

namespace Theta3

open ThreePhaseMatch

/-- `Q(z) = 𝖻 − d z²`, with `𝖻 = |c| + 1/2` and `d = |c| − 1/2` (Section 15.2). -/
def Q3 (θ w : ℝ) : ℝ := bb θ - dd θ * w ^ 2

/-- `J₃(u) = ∫₁ᵘ dw / Q(w)`, the rescaled meeting time (15.11). -/
def J3 (θ u : ℝ) : ℝ := ∫ w in (1 : ℝ)..u, 1 / Q3 θ w

/-- `Z_*(h/s) = 1 + S₁(h)/(s C₀(h) + d S₁(h))`, the normalized speed that makes the middle
arms meet after time `h` (Lemma 15.2.1). -/
def Zm (θ h : ℝ) : ℝ := 1 + S₁ θ h / Dm θ h

lemma hasDerivAt_Zm {θ h : ℝ} (hD : Dm θ h ≠ 0) :
    HasDerivAt (Zm θ) (sin θ / Dm θ h ^ 2) h := by
  have := ((hasDerivAt_S₁ θ h).div (hasDerivAt_Dm θ h) hD).const_add 1
  refine this.congr_deriv ?_
  have hCS := C₀_sq_sub θ h
  congr 1
  unfold Dm
  linear_combination (sin θ) * hCS

lemma Q3_Zm {θ h : ℝ} (hs : sin θ ≠ 0) (hD : Dm θ h ≠ 0) :
    Q3 θ (Zm θ h) = sin θ ^ 2 / Dm θ h ^ 2 := by
  have hid := Dm_identity hs h
  unfold Q3 Zm
  field_simp
  linear_combination hid

section Obtuse

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

omit hθ1 hθ2 in
lemma Zm_zero : Zm θ 0 = 1 := by simp [Zm, S₁_zero]

lemma one_le_Zm {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : 1 ≤ Zm θ h := by
  have hD := Dm_pos hθ1 hθ2 hh
  have hS := S₁_nonneg (sin_pos' hθ1 hθ2).ne' hh.1 (by linarith [hh.2])
  unfold Zm
  have := div_nonneg hS hD.le
  linarith

lemma Q3_Zm_pos {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : 0 < Q3 θ (Zm θ h) := by
  rw [Q3_Zm (sin_pos' hθ1 hθ2).ne' (Dm_pos hθ1 hθ2 hh).ne']
  have := sin_pos' hθ1 hθ2
  have := Dm_pos hθ1 hθ2 hh
  positivity

/-- **The meeting time** (15.11): `s J₃(Z_*(h/s)) = h` for `0 ≤ h ≤ θ/2`. -/
lemma J3_Zm {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : sin θ * J3 θ (Zm θ h) = h := by
  have hs := sin_pos' hθ1 hθ2
  have hD : ∀ x ∈ Icc 0 h, 0 < Dm θ x := fun x hx =>
    Dm_pos hθ1 hθ2 ⟨hx.1, hx.2.trans hh.2⟩
  have hcont : ContinuousOn (Zm θ) (uIcc 0 h) := by
    rw [uIcc_of_le hh.1]
    intro x hx
    exact (hasDerivAt_Zm (hD x hx).ne').continuousAt.continuousWithinAt
  have key := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := fun w => 1 / Q3 θ w)
    hcont (f' := fun x => sin θ / Dm θ x ^ 2)
    (fun x hx => by
      rw [min_eq_left hh.1, max_eq_right hh.1] at hx
      exact hasDerivAt_Zm (hD x (Ioo_subset_Icc_self hx)).ne')
    (fun x _ => by positivity)
  rw [Zm_zero] at key
  unfold J3
  rw [← key]
  have : ∀ x ∈ uIcc 0 h, ((fun w => 1 / Q3 θ w) ∘ Zm θ) x * (sin θ / Dm θ x ^ 2) = 1 / sin θ := by
    intro x hx
    rw [uIcc_of_le hh.1] at hx
    simp only [Function.comp]
    rw [Q3_Zm hs.ne' (hD x hx).ne']
    have := (hD x hx).ne'
    field_simp
  rw [intervalIntegral.integral_congr this]
  simp
  field_simp

omit hθ1 hθ2 in
lemma Q3_one : Q3 θ 1 = 1 := by unfold Q3 bb dd; ring

omit hθ1 hθ2 in
/-- `Q > 0` between `1` and any `w ≥ 1` with `Q(w) > 0`. -/
lemma Q3_pos_of_le {w x : ℝ} (hw : 0 < Q3 θ w) (h1 : 1 ≤ x) (hx : x ≤ w)
    (hb : 0 < bb θ) : 0 < Q3 θ x := by
  unfold Q3 at *
  rcases le_or_gt (dd θ) 0 with hd | hd
  · nlinarith
  · have : x ^ 2 ≤ w ^ 2 := by nlinarith
    nlinarith

lemma J3_lt {w₁ w₂ : ℝ} (h1 : 1 ≤ w₁) (h12 : w₁ < w₂) (hQ : 0 < Q3 θ w₂) :
    J3 θ w₁ < J3 θ w₂ := by
  have hb := bb_pos hθ1 hθ2
  have hpos : ∀ x ∈ Icc 1 w₂, 0 < Q3 θ x := fun x hx => Q3_pos_of_le hQ hx.1 hx.2 hb
  have hc : ContinuousOn (fun w => 1 / Q3 θ w) (Icc 1 w₂) := by
    apply ContinuousOn.div continuousOn_const (by unfold Q3; fun_prop)
    exact fun x hx => (hpos x hx).ne'
  have hi : ∀ a b, a ∈ Icc 1 w₂ → b ∈ Icc 1 w₂ →
      IntervalIntegrable (fun w => 1 / Q3 θ w) MeasureTheory.volume a b := by
    intro a b ha hb'
    exact (hc.mono (uIcc_subset_Icc ha hb')).intervalIntegrable
  have h1m : (1 : ℝ) ∈ Icc 1 w₂ := ⟨le_rfl, by linarith⟩
  have hw1 : w₁ ∈ Icc 1 w₂ := ⟨h1, h12.le⟩
  have hw2 : w₂ ∈ Icc 1 w₂ := ⟨by linarith, le_rfl⟩
  unfold J3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ h1m hw1) (hi _ _ hw1 hw2)]
  have : 0 < ∫ w in w₁..w₂, 1 / Q3 θ w := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _ hw1 hw2)
    · intro x hx
      exact one_div_pos.2 (hpos x ⟨by linarith [hx.1], hx.2.le⟩)
    · exact h12
  linarith

/-- `Q(U) > 0` at the matched speed. -/
lemma Uspeed_eq_Zm : Uspeed θ = Zm θ (θ / 2 - threePhaseAngle θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have hF : Fu (Uspeed θ) θ (threePhaseAngle θ) = 0 := by
    unfold Fu Uspeed; field_simp; ring
  have hP := Pm_of_Fu_zero hF
  rw [((spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)).2] at hP
  have hD := Dm_pos hθ1 hθ2 (h := θ / 2 - threePhaseAngle θ) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have : (Uspeed θ - 1) * Dm θ (θ / 2 - threePhaseAngle θ) -
      S₁ θ (θ / 2 - threePhaseAngle θ) = 0 := by
    rcases mul_eq_zero.1 hP.symm with h | h
    · exact absurd h (mul_pos hs hσ).ne'
    · exact h
  have h2 : S₁ θ (θ / 2 - threePhaseAngle θ) / Dm θ (θ / 2 - threePhaseAngle θ) =
      Uspeed θ - 1 := by
    rw [div_eq_iff hD.ne']; linarith
  unfold Zm
  linarith

lemma Q3_Uspeed_pos : 0 < Q3 θ (Uspeed θ) := by
  have hr := root_mem hθ1 hθ2
  rw [Uspeed_eq_Zm hθ1 hθ2]
  exact Q3_Zm_pos hθ1 hθ2 ⟨by linarith [hr.2], by linarith [hr.1]⟩

end Obtuse

/-! ## The excess time `H₃` -/

/-- The trial switch `φ(θ, u)`: the root in `(0, θ/2)` of `𝖻 cos t − s u sin t = 1/2`
(proof of Theorem 13.6.1(a)). -/
def trialSwitch (θ u : ℝ) : ℝ := Classical.epsilon fun t => t ∈ Ioo 0 (θ / 2) ∧ Fu u θ t = 0

/-- The excess time `H₃(θ, u) = φ(θ, u) + s J₃(u) − θ/2` of (15.11): positive when the
middle arms, started at normalized speed `u`, have not met at the midpoint. -/
def H3 (θ u : ℝ) : ℝ := trialSwitch θ u + sin θ * J3 θ u - θ / 2

section Obtuse

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma trialSwitch_spec {u : ℝ} (hu : 1 ≤ u) :
    trialSwitch θ u ∈ Ioo 0 (θ / 2) ∧ Fu u θ (trialSwitch θ u) = 0 :=
  Classical.epsilon_spec (p := fun t => t ∈ Ioo 0 (θ / 2) ∧ Fu u θ t = 0)
    (let ⟨t, ht, hF⟩ := exists_Fu_root hθ1 hθ2 hu; ⟨t, ht, hF⟩)

/-- **The sign of the excess time** (proof of Theorem 13.6.1(a)): for `u ≥ 1` with
`Q(u) > 0`, `H₃(θ, u) < 0` exactly when the matched speed exceeds `u`. -/
lemma H3_neg_iff {u : ℝ} (hu : 1 ≤ u) (hQ : 0 < Q3 θ u) : H3 θ u < 0 ↔ u < Uspeed θ := by
  have hs := sin_pos' hθ1 hθ2
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 hu
  set t := trialSwitch θ u with htdef
  have hh : θ / 2 - t ∈ Icc 0 (θ / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hJ := J3_Zm hθ1 hθ2 hh
  have hD := Dm_pos hθ1 hθ2 hh
  have hZ1 := one_le_Zm hθ1 hθ2 hh
  have hQZ := Q3_Zm_pos hθ1 hθ2 hh
  have hH : H3 θ u = sin θ * (J3 θ u - J3 θ (Zm θ (θ / 2 - t))) := by
    unfold H3; rw [← htdef]; linarith
  have hlt : u < Zm θ (θ / 2 - t) ↔ (u - 1) * Dm θ (θ / 2 - t) < S₁ θ (θ / 2 - t) := by
    unfold Zm; rw [← lt_div_iff₀ hD]; constructor <;> intro h <;> linarith
  rw [hH, ← Fu_root_iff hθ1 hθ2]
  constructor
  · intro hneg
    have hJ' : J3 θ u < J3 θ (Zm θ (θ / 2 - t)) := by
      by_contra hc; push Not at hc; nlinarith
    have huZ : u < Zm θ (θ / 2 - t) := by
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · linarith [J3_lt hθ1 hθ2 hZ1 hc hQ]
      · rw [hc] at hJ'; linarith
    exact Fu_root_pos hθ1 hθ2 (by linarith) ht hF (hlt.1 huZ)
  · intro hpos
    by_contra hc; push Not at hc
    have hJ' : J3 θ (Zm θ (θ / 2 - t)) ≤ J3 θ u := by
      by_contra hc'; push Not at hc'; nlinarith
    have hZu : Zm θ (θ / 2 - t) ≤ u := by
      by_contra hc'; push Not at hc'
      linarith [J3_lt hθ1 hθ2 hu hc' hQZ]
    have hle : S₁ θ (θ / 2 - t) ≤ (u - 1) * Dm θ (θ / 2 - t) := by
      by_contra hc'; push Not at hc'; linarith [hlt.2 hc']
    rcases hle.lt_or_eq with hle | heq
    · linarith [Fu_root_neg hθ1 hθ2 (by linarith) ht hF hle]
    · have hP : Pm θ t = 0 := by rw [Pm_of_Fu_zero hF, ← heq]; ring
      have hspec : ThreePhaseSpec θ t := (spec_iff hθ1 hθ2).2 ⟨ht, hP⟩
      have := (existsUnique_of_obtuse hθ1 hθ2).unique hspec (threePhaseAngle_spec hθ1 hθ2)
      rw [← this, hF] at hpos
      exact lt_irrefl _ hpos

lemma H3_Uspeed : H3 θ (Uspeed θ) = 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have hU1 := (one_lt_Uspeed hθ1 hθ2).le
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 hU1
  have hF1 : Fu (Uspeed θ) θ (threePhaseAngle θ) = 0 := by
    unfold Fu Uspeed; field_simp; ring
  have heq : trialSwitch θ (Uspeed θ) = threePhaseAngle θ := by
    have hb := bb_pos hθ1 hθ2
    exact (Fu_strictAntiOn hs hb (by linarith)).injOn
      ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩ ⟨hr.1.le, by linarith [hr.2, pi_pos]⟩
      (hF.trans hF1.symm)
  have hJ := J3_Zm hθ1 hθ2 (h := θ / 2 - threePhaseAngle θ) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [← Uspeed_eq_Zm hθ1 hθ2] at hJ
  unfold H3
  rw [heq, hJ]
  ring

end Obtuse

/-! ## The matched speed at the right end of `I₃` (Lemma 15.2.3, first sign) -/

lemma cos_half_θR : cos (θR / 2) = sqrt 10 / 10 := by
  obtain ⟨h1, h2⟩ := θR_obtuse
  rw [cos_half (by linarith [pi_pos]) h2.le, cos_θR,
    show (1 + -(4 / 5) : ℝ) / 2 = (sqrt 10 / 10) ^ 2 by
      rw [div_pow, sq_sqrt (by norm_num)]; norm_num]
  exact sqrt_sq (by positivity)

lemma sin_half_θR : sin (θR / 2) = 3 * sqrt 10 / 10 := by
  obtain ⟨h1, h2⟩ := θR_obtuse
  rw [sin_half_eq_sqrt (by linarith [pi_pos]) (by linarith [pi_pos]), cos_θR,
    show (1 - -(4 / 5) : ℝ) / 2 = (3 * sqrt 10 / 10) ^ 2 by
      rw [div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num]
  exact sqrt_sq (by positivity)

lemma cos_0652_ge : (0.79486 : ℝ) ≤ cos 0.652 := by
  rw [cos_eq_sin_half]
  have h := sin_upper (x := (0.652 : ℝ) / 2) (by norm_num) (by norm_num)
  have h0 : 0 ≤ sin ((0.652 : ℝ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  norm_num at h h0 ⊢
  nlinarith

lemma sin_0652_le : sin 0.652 ≤ (0.6068 : ℝ) := by
  have hc := cos_0652_ge
  have hs : 0 ≤ sin (0.652 : ℝ) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  have := sin_sq_add_cos_sq (0.652 : ℝ)
  nlinarith

lemma sqrt3_bounds' : 1.73205 < sqrt 3 ∧ sqrt 3 < 1.73206 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma sqrt10_bounds : 3.16227 < sqrt 10 ∧ sqrt 10 < 3.16228 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma bb_θR : bb θR = 13 / 10 := by unfold bb; rw [cos_θR]; norm_num

lemma dd_θR : dd θR = 3 / 10 := by unfold dd; rw [cos_θR]; norm_num

/-- At the trial speed `√3` and the angle `arccos (-4/5)`, the trial switch lies before
`θ/2 − 0.652`. -/
lemma Fu_θR_sqrt3 : Fu (sqrt 3) θR (θR / 2 - 0.652) < 0 := by
  have hc := cos_0652_ge
  have hs := sin_0652_le
  obtain ⟨r1, r2⟩ := sqrt3_bounds'
  obtain ⟨q1, q2⟩ := sqrt10_bounds
  unfold Fu
  rw [bb_θR, sin_θR, cos_sub, sin_sub, cos_half_θR, sin_half_θR]
  have e : 13 / 10 * (sqrt 10 / 10 * cos 0.652 + 3 * sqrt 10 / 10 * sin 0.652) -
      sqrt 3 * (3 / 5) * (3 * sqrt 10 / 10 * cos 0.652 - sqrt 10 / 10 * sin 0.652) - 1 / 2 =
      sqrt 10 / 10 * ((13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 + (39 / 10 + 3 / 5 * sqrt 3) *
        sin 0.652) - 1 / 2 := by ring
  rw [e]
  have k1 : (13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 ≤ (13 / 10 - 9 / 5 * 1.73205) * 0.79486 := by
    have : (13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 ≤ (13 / 10 - 9 / 5 * sqrt 3) * 0.79486 :=
      mul_le_mul_of_nonpos_left hc (by linarith)
    nlinarith
  have k2 : (39 / 10 + 3 / 5 * sqrt 3) * sin 0.652 ≤ (39 / 10 + 3 / 5 * 1.73206) * 0.6068 := by
    have h0 : 0 ≤ sin (0.652 : ℝ) :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
    exact mul_le_mul (by linarith) hs h0 (by norm_num)
  have hB : (13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 + (39 / 10 + 3 / 5 * sqrt 3) * sin 0.652 ≤
      1.5524 := by norm_num at k1 k2 ⊢; linarith
  have : sqrt 10 / 10 * ((13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 +
      (39 / 10 + 3 / 5 * sqrt 3) * sin 0.652) ≤ 3.16228 / 10 * 1.5524 := by
    rcases le_or_gt 0 ((13 / 10 - 9 / 5 * sqrt 3) * cos 0.652 +
      (39 / 10 + 3 / 5 * sqrt 3) * sin 0.652) with h | h
    · exact mul_le_mul (by linarith) hB h (by norm_num)
    · nlinarith
  norm_num at this ⊢
  linarith

/-- **Lemma 15.2.3** (first sign, `H₃(Θ(4/5), √3) < 0`): the matched speed at
`arccos (-4/5)` exceeds `√3`. -/
theorem sqrt3_lt_Uspeed_θR : sqrt 3 < Uspeed θR := by
  obtain ⟨hθ1, hθ2⟩ := θR_obtuse
  have hs := sin_pos' hθ1 hθ2
  have hb := bb_pos hθ1 hθ2
  obtain ⟨r1, r2⟩ := sqrt3_bounds'
  obtain ⟨t, ht, hF⟩ := exists_Fu_root hθ1 hθ2 (u := sqrt 3) (by linarith)
  have hθRl := θR_le
  have hpi := pi_gt_d4
  have hθRg : 2.48 < θR := by
    have := arccos_four_fifths_ge
    rw [θR, arccos_neg]
    have : arccos (4 / 5) ≤ 0.66 := by
      calc arccos (4 / 5) ≤ arccos (cos 0.66) := by
            apply arccos_le_arccos
            have := cos_bound (x := (0.66 : ℝ)) (by norm_num [abs_of_pos])
            norm_num [abs_of_pos] at this ⊢
            linarith [(abs_le.1 this).2]
        _ = 0.66 := arccos_cos (by norm_num) (by linarith [pi_gt_three])
    linarith
  have htlt : t < θR / 2 - 0.652 := by
    by_contra hc; push Not at hc
    have := (Fu_strictAntiOn (u := sqrt 3) hs hb (by linarith)).antitoneOn
      ⟨by linarith, by linarith⟩ ⟨ht.1.le, by linarith [ht.2]⟩ hc
    linarith [Fu_θR_sqrt3]
  set h := θR / 2 - t with hh
  have hh0 : 0.652 < h := by rw [hh]; linarith
  have hh1 : h < 1.6 := by rw [hh]; linarith [ht.1, pi_lt_d4]
  have hC : 0 < C₀ θR h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by rw [hh]; linarith [ht.1])
  have hP := S₁_ge_pade hθ1 hθ2 (h := h) (by linarith) (by linarith [pi_gt_three])
  rw [kappa3Sq_θR] at hP
  have hρ : 0.565 * C₀ θR h ≤ S₁ θR h := by
    have : 0.565 * (3 + 39 / 36 * h ^ 2) ≤ 3 * h := by nlinarith
    nlinarith
  have hlt : (sqrt 3 - 1) * Dm θR (θR / 2 - t) < S₁ θR (θR / 2 - t) := by
    rw [← hh]
    unfold Dm
    rw [sin_θR, dd_θR]
    have hS0 : 0 ≤ S₁ θR h := by nlinarith
    have k1 : (sqrt 3 - 1) * (3 / 5 * C₀ θR h) ≤ 0.73206 * (3 / 5 * C₀ θR h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k2 : (sqrt 3 - 1) * (3 / 10 * S₁ θR h) ≤ 0.73206 * (3 / 10 * S₁ θR h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  exact (Fu_root_iff hθ1 hθ2).1 (Fu_root_pos hθ1 hθ2 (by linarith) ht hF hlt)

/-! ## The matched speed decreases -/

/-- **Lemma 15.2.2** (integrated form of `∂θ H₃(θ, u) > 0`): for `u ≥ √3`, the excess time
`H₃(·, u)` is strictly increasing on the part of `I₃` where `Q(u) > 0`. The paper proves
`∂θ H₃ > 0` for `0 ≤ 𝖺 ≤ 4/5`, `u ≥ √3`, `Q(u) > 0`. Open obligation. -/
def ThreeTimeAngle : Prop :=
  ∀ u, sqrt 3 ≤ u → StrictMonoOn (fun θ => H3 θ u) {θ | θ ∈ threePhaseRange ∧ 0 < Q3 θ u}

lemma Q3_eq (θ w : ℝ) : Q3 θ w = (1 + w ^ 2) / 2 + cos θ * (w ^ 2 - 1) := by
  unfold Q3 bb dd; ring

/-- **Theorem 13.6.1(b)**, the monotonicity of the matched speed, from Lemma 15.2.2
(`ThreeTimeAngle`) and the first sign of Lemma 15.2.3 (`sqrt3_lt_Uspeed_θR`), as in the
paper: `U > √3` on `I₃` and `U' = −∂θH₃/∂uH₃ < 0`. -/
theorem Uspeed_strictAntiOn (hT : ThreeTimeAngle) : StrictAntiOn Uspeed threePhaseRange := by
  have hR := sqrt3_lt_Uspeed_θR
  obtain ⟨r1, -⟩ := sqrt3_bounds'
  have hQ3 : ∀ θ ∈ threePhaseRange, 0 < Q3 θ (sqrt 3) := by
    intro θ hθ
    obtain ⟨-, -, hc, -⟩ := mem_range_bounds hθ
    rw [Q3_eq, sq_sqrt (by norm_num)]; linarith
  have hRmem : θR ∈ threePhaseRange := θR_mem'
  -- `U > √3` on `I₃`
  have hU3 : ∀ θ ∈ threePhaseRange, sqrt 3 < Uspeed θ := by
    intro θ hθ
    obtain ⟨h1, h2, -, -⟩ := mem_range_bounds hθ
    obtain ⟨g1, g2⟩ := θR_obtuse
    have hRneg : H3 θR (sqrt 3) < 0 := (H3_neg_iff g1 g2 (by linarith) (hQ3 _ hRmem)).2 hR
    have hle := (hT (sqrt 3) le_rfl).monotoneOn ⟨hθ, hQ3 θ hθ⟩ ⟨hRmem, hQ3 _ hRmem⟩ hθ.2
    exact (H3_neg_iff h1 h2 (by linarith) (hQ3 θ hθ)).1 (lt_of_le_of_lt hle hRneg)
  intro θ hθ θ' hθ' hlt
  obtain ⟨h1, h2, -, -⟩ := mem_range_bounds hθ
  obtain ⟨h1', h2', -, -⟩ := mem_range_bounds hθ'
  set u := Uspeed θ' with hu
  have hu3 : sqrt 3 < u := hU3 θ' hθ'
  have hQ' : 0 < Q3 θ' u := Q3_Uspeed_pos h1' h2'
  have hcos : cos θ' < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) h2'.le hlt
  have hu1 : 1 < u ^ 2 := by nlinarith
  have hQ : 0 < Q3 θ u := by
    rw [Q3_eq] at hQ' ⊢
    nlinarith
  have hmono := hT u hu3.le ⟨hθ, hQ⟩ ⟨hθ', hQ'⟩ hlt
  simp only at hmono
  rw [hu, H3_Uspeed h1' h2', ← hu] at hmono
  exact (H3_neg_iff h1 h2 (by linarith) hQ).1 hmono

theorem matchedSpeedAntitone (hT : ThreeTimeAngle) : MatchedSpeedAntitone :=
  (Uspeed_strictAntiOn hT).antitoneOn

/-- Theorem 13.6.1(c) in full, from Lemma 15.2.2. -/
theorem theta3_existsUnique' (hT : ThreeTimeAngle) : ∃! x, Theta3Spec x :=
  theta3_existsUnique (matchedSpeedAntitone hT)

end Theta3

end AngledSofa
