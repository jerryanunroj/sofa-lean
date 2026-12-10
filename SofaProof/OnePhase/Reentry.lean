import SofaProof.OnePhase.Walls

/-!
# The inner walls do not re-enter (Lemma 8.5.3)

Throughout `0 < θ < π / 2`.  For `t ≤ t'` let `Γ(t, t') = (q(t') - q(t)) · u_β(t)`.  We show
`Γ ≥ 0` when `E = e^{θ cot θ} ≥ 1 + 2c - c²`, which holds for `θ ≤ φ*` by Lemma 8.6.1.

* `t' ↦ Γ(t, t')` has an antitone derivative (the argument of Lemma 8.5.1), so it is at least
  `min(Γ(t, t), Γ(t, θ)) = min(0, H(t))`, `H(t) = Γ(t, θ)`.
* `H` has the closed form `H(t) = (1 + c - e^{k t}) / c - cos t + B sin t` (`H_eq`), with
  `H(0) = H(θ) = 0`, `H'' + H = φ` strictly decreasing and `H'(0) = (E - (1 + 2c - c²)) / (s c)`.
  The argument of Lemma 8.5.2 then gives `H ≥ 0`.  We avoid the limit at `t = 0`: where
  `φ ≥ 0`, the functions `N = H' sin - H cos` and `R = H sin + H' cos` increase, and
  `H' = N sin + R cos ≥ 0`; where `φ ≤ 0`, the quotient `H / sin` has derivative `N / sin²`
  with `N` decreasing.

Consequently no open wedge `W(t)` contains a point `q(t')` of the corner path
(`not_inWedge_Q`), and no wedge reaches the parts of the upper half-plane to the right of
`q(0)` and to the left of `q(θ)`.
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set

section

variable {θ : ℝ}

/-- `(q(t) - y(t)) · u_β(t) = -1`: the inner corner lies on the inner wall. -/
theorem bval_Q_self (θ t : ℝ) : bval θ t (Q1 θ t) (Q2 θ t) = -1 := by
  simp only [bval, Q1, Q2]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t

/-- `(q(t) - y(t)) · u_α(t) = -1`. -/
theorem aval_Q_self (hs : sin θ ≠ 0) (t : ℝ) : aval θ t (Q1 θ t) (Q2 θ t) = -1 := by
  have h := bval_Q_self θ (θ - t)
  rw [bval_eq_aval, sub_sub_cancel, Q1_sub hs, Q2_sub hs] at h
  rwa [show 2 * m θ - (2 * m θ - Q1 θ t) = Q1 θ t by ring] at h

/-- The constant `B` in the closed form of `H`. -/
def B (θ : ℝ) : ℝ :=
  (exp (cos θ / sin θ * θ) - 1 - cos θ + cos θ ^ 2) / (cos θ * sin θ)

/-- `H(t) = Γ(t, θ)` in closed form. -/
def H (θ t : ℝ) : ℝ := (1 + cos θ - exp (cos θ / sin θ * t)) / cos θ - cos t + B θ * sin t

/-- `H'`. -/
def H' (θ t : ℝ) : ℝ :=
  -(cos θ / sin θ * exp (cos θ / sin θ * t)) / cos θ + sin t + B θ * cos t

/-- `φ = H'' + H = 1 - F / s`. -/
def phi (θ t : ℝ) : ℝ := (1 + cos θ) / cos θ - exp (cos θ / sin θ * t) / (sin θ ^ 2 * cos θ)

/-- `N = H' sin - H cos`. -/
def N (θ t : ℝ) : ℝ :=
  1 - (1 + cos θ) * cos t / cos θ +
    exp (cos θ / sin θ * t) * (cos t - cos θ / sin θ * sin t) / cos θ

/-- `R = H sin + H' cos`. -/
def R (θ t : ℝ) : ℝ :=
  (1 + cos θ - exp (cos θ / sin θ * t)) * sin t / cos θ -
    cos θ / sin θ * exp (cos θ / sin θ * t) * cos t / cos θ + B θ

theorem hasDerivAt_H (θ t : ℝ) : HasDerivAt (H θ) (H' θ t) t := by
  have h := ((((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp.const_sub (1 + cos θ)).div_const
    (cos θ)).sub (hasDerivAt_cos t) |>.add ((hasDerivAt_sin t).const_mul (B θ))
  refine h.congr_deriv ?_
  simp only [H', id, mul_one]
  ring

theorem N_eq (hc : cos θ ≠ 0) (t : ℝ) : N θ t = H' θ t * sin t - H θ t * cos t := by
  simp only [N, H', H]
  generalize exp (cos θ / sin θ * t) = e
  field_simp
  linear_combination (-(cos θ)) * sin_sq_add_cos_sq t

theorem H'_eq (hc : cos θ ≠ 0) (t : ℝ) : H' θ t = N θ t * sin t + R θ t * cos t := by
  simp only [N, H', R]
  generalize exp (cos θ / sin θ * t) = e
  field_simp
  linear_combination (cos θ * e / sin θ) * sin_sq_add_cos_sq t

theorem hasDerivAt_N (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (N θ) (phi θ t * sin t) t := by
  have he := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have h := ((((hasDerivAt_cos t).const_mul (1 + cos θ)).div_const (cos θ)).const_sub 1).add
    ((he.mul ((hasDerivAt_cos t).sub ((hasDerivAt_sin t).const_mul (cos θ / sin θ)))).div_const
      (cos θ))
  refine h.congr_deriv ?_
  simp only [phi, id, mul_one, Pi.sub_apply]
  generalize exp (cos θ / sin θ * t) = e
  field_simp
  linear_combination (-(sin t * e)) * sin_sq_add_cos_sq θ

theorem hasDerivAt_R (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (R θ) (phi θ t * cos t) t := by
  have he := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have h := ((((he.const_sub (1 + cos θ)).mul (hasDerivAt_sin t)).div_const (cos θ)).sub
    (((he.const_mul (cos θ / sin θ)).mul (hasDerivAt_cos t)).div_const (cos θ))).add_const (B θ)
  refine h.congr_deriv ?_
  simp only [phi, id, mul_one]
  generalize exp (cos θ / sin θ * t) = e
  field_simp
  linear_combination (-(e * cos t)) * sin_sq_add_cos_sq θ

theorem H_zero (hc : cos θ ≠ 0) : H θ 0 = 0 := by
  simp only [H, mul_zero, exp_zero, cos_zero, sin_zero]
  field_simp
  ring

theorem H_self (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : H θ θ = 0 := by
  simp only [H, B]
  field_simp
  ring

theorem N_zero (hc : cos θ ≠ 0) : N θ 0 = 0 := by
  simp only [N, mul_zero, exp_zero, cos_zero, sin_zero]
  field_simp
  ring

theorem R_zero : R θ 0 = H' θ 0 := by
  simp [R, H']
  ring

/-- **`H` is `Γ(·, θ)`**: `(q(θ) - q(t)) · u_β(t) = H(t)`. -/
theorem H_eq (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    bval θ t (Q1 θ θ) (Q2 θ θ) + 1 = H θ t := by
  rw [Q1_self hs hc, Q2_self hs hc]
  simp only [bval, Y1, Y2, H, B, m, F, G, sin_sub, cos_sub]
  generalize exp (cos θ / sin θ * t) = e
  generalize exp (cos θ / sin θ * θ) = E
  field_simp
  linear_combination (-sin t + sin θ * (sin t ^ 2 + cos t ^ 2)) * sin_sq_add_cos_sq θ +
    (sin θ - sin θ * e) * sin_sq_add_cos_sq t

/-! ## `H ≥ 0` (Lemmas 8.5.2 and 8.5.3) -/

theorem H'_zero_nonneg (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) : 0 ≤ H' θ 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have e : H' θ 0 = (exp (cos θ / sin θ * θ) - (1 + 2 * cos θ - cos θ ^ 2)) / (cos θ * sin θ) := by
    simp only [H', B, mul_zero, exp_zero, sin_zero, cos_zero, mul_one, add_zero]
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

theorem hasDerivAt_quot (hc : cos θ ≠ 0) {u : ℝ} (hu : sin u ≠ 0) :
    HasDerivAt (fun u => H θ u / sin u) (N θ u / sin u ^ 2) u := by
  have h := (hasDerivAt_H θ u).div (hasDerivAt_sin u) hu
  refine h.congr_deriv ?_
  rw [N_eq hc]

/-- Where `φ ≥ 0` from the start, `H ≥ 0`: `N` and `R` increase from `N(0) = 0` and
`R(0) = H'(0) ≥ 0`, so `H' = N sin + R cos ≥ 0`. -/
theorem H_nonneg_of_phi (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {T : ℝ} (hT : T ≤ θ)
    (hφ : ∀ u ∈ Icc 0 T, 0 ≤ phi θ u) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ H θ t := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hsin : ∀ u ∈ Icc 0 T, 0 ≤ sin u := fun u hu =>
    sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_pos])
  have hcos : ∀ u ∈ Icc 0 T, 0 ≤ cos u := fun u hu =>
    cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
  have hN := monotoneOn_Icc_of_hasDerivAt (hasDerivAt_N hs.ne' hc.ne') (a := 0) (b := T)
    fun u hu => mul_nonneg (hφ u (Ioo_subset_Icc_self hu)) (hsin u (Ioo_subset_Icc_self hu))
  have hR := monotoneOn_Icc_of_hasDerivAt (hasDerivAt_R hs.ne' hc.ne') (a := 0) (b := T)
    fun u hu => mul_nonneg (hφ u (Ioo_subset_Icc_self hu)) (hcos u (Ioo_subset_Icc_self hu))
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hH := monotoneOn_Icc_of_hasDerivAt (hasDerivAt_H θ) (a := 0) (b := T) fun u hu => by
    have hu' := Ioo_subset_Icc_self hu
    have h2 := hN ⟨le_rfl, hT0⟩ hu' hu'.1
    have h3 := hR ⟨le_rfl, hT0⟩ hu' hu'.1
    rw [N_zero hc.ne'] at h2
    rw [R_zero] at h3
    have h4 := H'_zero_nonneg h0 h1 hE
    rw [H'_eq hc.ne']
    have := hsin u hu'
    have := hcos u hu'
    have : 0 ≤ R θ u := le_trans h4 h3
    positivity
  have := hH ⟨le_rfl, hT0⟩ ht ht.1
  rwa [H_zero hc.ne'] at this

/-- **`H ≥ 0` on `[0, θ]`** when `e^{θ cot θ} ≥ 1 + 2c - c²` (Lemma 8.5.3 with Lemma 8.5.2). -/
theorem H_nonneg (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    0 ≤ H θ t := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hk : 0 < cos θ / sin θ := div_pos hc hs
  have hX : 0 < sin θ ^ 2 * (1 + cos θ) := by positivity
  set t0 := log (sin θ ^ 2 * (1 + cos θ)) / (cos θ / sin θ) with ht0
  have hφle : ∀ u, u ≤ t0 → 0 ≤ phi θ u := fun u hu => by
    have h2 : cos θ / sin θ * u ≤ log (sin θ ^ 2 * (1 + cos θ)) := by
      rw [ht0, le_div_iff₀ hk] at hu; linarith
    have h3 := (le_log_iff_exp_le hX).mp h2
    simp only [phi]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hc]
    nlinarith
  have hφge : ∀ u, t0 ≤ u → phi θ u ≤ 0 := fun u hu => by
    have h2 : log (sin θ ^ 2 * (1 + cos θ)) ≤ cos θ / sin θ * u := by
      rw [ht0, div_le_iff₀ hk] at hu; linarith
    have h3 : sin θ ^ 2 * (1 + cos θ) ≤ exp (cos θ / sin θ * u) := by
      rw [← exp_log hX]; exact exp_le_exp.mpr h2
    simp only [phi]
    rw [sub_nonpos, div_le_div_iff₀ hc (by positivity)]
    nlinarith
  rcases eq_or_lt_of_le ht.1 with htz | htpos
  · rw [← htz, H_zero hc.ne']
  by_cases htt0 : t ≤ t0
  · exact H_nonneg_of_phi h0 h1 hE ht.2 (fun u hu => hφle u (by linarith [hu.2])) ⟨ht.1, le_rfl⟩
  push Not at htt0
  set a := max t0 0 with ha
  have hsinpos : ∀ u ∈ Icc t θ, 0 < sin u := fun u hu =>
    sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
  have hNanti := antitoneOn_Icc_of_hasDerivAt (hasDerivAt_N hs.ne' hc.ne') (a := a) (b := θ)
    fun u hu => mul_nonpos_of_nonpos_of_nonneg (hφge u (by linarith [hu.1, le_max_left t0 0]))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1, le_max_right t0 0])
        (by linarith [hu.2, pi_pos]))
  have hta : a ≤ t := max_le htt0.le ht.1
  have hamem : a ∈ Icc a θ := ⟨le_rfl, hta.trans ht.2⟩
  have htmem : t ∈ Icc a θ := ⟨hta, ht.2⟩
  by_cases hN : N θ t ≤ 0
  · -- `H / sin` decreases on `[t, θ]` down to `H(θ) / sin θ = 0`
    have hP := antitoneOn_Icc_of_hasDerivAt' (f := fun u => H θ u / sin u)
      (a := t) (b := θ) (fun u hu => hasDerivAt_quot hc.ne' (hsinpos u hu).ne') fun u hu => by
        have : N θ u ≤ N θ t := hNanti htmem ⟨by linarith [hu.1], hu.2.le⟩ hu.1.le
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have := hP ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    simp only [H_self hs.ne' hc.ne', zero_div] at this
    have hst := hsinpos t ⟨le_rfl, ht.2⟩
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hst)
  · push Not at hN
    by_cases ht00 : t0 ≤ 0
    · have ha0 : a = 0 := by rw [ha]; exact max_eq_right ht00
      have := hNanti hamem htmem hta
      rw [ha0, N_zero hc.ne'] at this
      linarith
    · push Not at ht00
      have ha0 : a = t0 := by rw [ha]; exact max_eq_left ht00.le
      have hsinpos' : ∀ u ∈ Icc t0 t, 0 < sin u := fun u hu =>
        sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, ht.2, pi_pos])
      have hP := monotoneOn_Icc_of_hasDerivAt' (f := fun u => H θ u / sin u)
        (a := t0) (b := t) (fun u hu => hasDerivAt_quot hc.ne' (hsinpos' u hu).ne') fun u hu => by
          have : N θ t ≤ N θ u :=
            hNanti ⟨by rw [ha0]; exact hu.1.le, by linarith [hu.2, ht.2]⟩ htmem hu.2.le
          exact div_nonneg (by linarith) (by positivity)
      have h2 := hP ⟨le_rfl, htt0.le⟩ ⟨htt0.le, le_rfl⟩ htt0.le
      have h3 : 0 ≤ H θ t0 :=
        H_nonneg_of_phi h0 h1 hE (by linarith [ht.2]) (fun u hu => hφle u hu.2)
          ⟨ht00.le, le_rfl⟩
      have h4 : 0 ≤ H θ t0 / sin t0 := div_nonneg h3 (hsinpos' t0 ⟨le_rfl, htt0.le⟩).le
      have h5 : 0 ≤ H θ t / sin t := le_trans h4 h2
      have hst := hsinpos' t ⟨htt0.le, le_rfl⟩
      exact (div_nonneg_iff.mp h5).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hst)

/-! ## The wedges miss the corner path (Lemma 8.5.3) -/

theorem hasDerivAt_bval_Q (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t x : ℝ) :
    HasDerivAt (fun x => bval θ t (Q1 θ x) (Q2 θ x))
      ((G θ x * sin (θ - x + t) - F θ x * sin (x - t)) / sin θ) x := by
  have h := ((((hasDerivAt_Q1 hs hc x).sub_const (Y1 θ t)).mul_const (sin t)).neg).add
    (((hasDerivAt_Q2 hs hc x).sub_const (Y2 θ t)).mul_const (cos t))
  refine h.congr_deriv ?_
  rw [sin_add (θ - x) t, sin_sub x t]
  ring

/-- **`Γ(t, t') ≥ 0` for `t ≤ t'`**: `(q(t') - y(t)) · u_β(t) ≥ -1`. -/
theorem bval_Q_ge (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc t θ) : -1 ≤ bval θ t (Q1 θ t') (Q2 θ t') := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hanti : AntitoneOn (fun x => (G θ x * sin (θ - x + t) - F θ x * sin (x - t)) / sin θ)
      (Icc t θ) := by
    intro x hx y hy hxy
    have hGy := G_pos h0 h1 hy.2
    have hFx := F_pos h0 h1 (by linarith [hx.1, ht.1] : 0 ≤ x)
    have hG : G θ y ≤ G θ x := (G_strictAnti h0 h1).antitone hxy
    have hF : F θ x ≤ F θ y := (F_strictMono h0 h1).monotone hxy
    have hs1 : sin (θ - y + t) ≤ sin (θ - x + t) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.2, ht.1, pi_pos])
        (by linarith [hx.1]) (by linarith)
    have hs2 : 0 ≤ sin (θ - y + t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.2, ht.1]) (by linarith [hy.1, pi_pos])
    have hs3 : sin (x - t) ≤ sin (y - t) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos])
        (by linarith [hy.2, ht.1]) (by linarith)
    have hs4 : 0 ≤ sin (x - t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, ht.1, pi_pos])
    have e1 := mul_le_mul hG hs1 hs2 (hGy.le.trans hG)
    have e2 := mul_le_mul hF hs3 hs4 (hFx.le.trans hF)
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have h := min_le_of_antitoneOn_deriv (hasDerivAt_bval_Q hs.ne' hc.ne' t) hanti ht'
  have e1 := bval_Q_self θ t
  have e2 := H_eq hs.ne' hc.ne' t
  have e3 := H_nonneg h0 h1 hE ht
  rw [e1] at h
  exact le_trans (le_min le_rfl (by linarith)) h

/-- **`(q(t') - y(t)) · u_α(t) ≥ -1` for `t' ≤ t`** (by reflection). -/
theorem aval_Q_ge (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 t) : -1 ≤ aval θ t (Q1 θ t') (Q2 θ t') := by
  have hs := sin_pos_of_acute h0 h1
  rw [aval_eq_bval, ← Q1_sub hs.ne', ← Q2_sub hs.ne']
  exact bval_Q_ge h0 h1 hE (mem_Icc_sub ht) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩

/-- **No open wedge contains a point of the corner path.** -/
theorem not_inWedge_Q (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) : ¬ InWedge θ t (Q1 θ t') (Q2 θ t') := by
  rintro ⟨ha, hb⟩
  rcases le_total t t' with h | h
  · linarith [bval_Q_ge h0 h1 hE ht ⟨h, ht'.2⟩]
  · linarith [aval_Q_ge h0 h1 hE ht ⟨ht'.1, h⟩]

/-- No wedge reaches the quadrant to the right of `q(0) = 0` above the floor. -/
theorem not_inWedge_right (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ¬ InWedge θ t x y := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rintro ⟨ha, -⟩
  have h := aval_Q_ge h0 h1 hE ht ⟨le_rfl, ht.1⟩
  rw [Q1_zero hs.ne' hc.ne', Q2_zero hc.ne'] at h
  have e := aval_sub θ t x y 0 0
  have h2 : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
  have h3 : 0 ≤ cos (θ - t) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩
  nlinarith [mul_nonneg hx h2, mul_nonneg hy h3]

/-- No wedge reaches the quadrant to the left of `q(θ) = (2m, 0)` above the floor. -/
theorem not_inWedge_left (h0 : 0 < θ) (h1 : θ < π / 2)
    (hE : 1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ)) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (hx : x ≤ 2 * m θ) (hy : 0 ≤ y) : ¬ InWedge θ t x y := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rintro ⟨-, hb⟩
  have h := bval_Q_ge h0 h1 hE ht ⟨ht.2, le_rfl⟩
  rw [Q1_self hs.ne' hc.ne', Q2_self hs.ne' hc.ne'] at h
  have e := bval_sub θ t x y (2 * m θ) 0
  have h2 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have h3 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) h2, mul_nonneg hy h3]

/-- Moving a point up never moves it into a wedge. -/
theorem not_inWedge_up (h1 : θ < π / 2) {t x y h : ℝ} (ht : t ∈ Icc 0 θ) (hh : 0 ≤ h)
    (hw : ¬ InWedge θ t x y) : ¬ InWedge θ t x (y + h) := by
  rintro ⟨ha, hb⟩
  apply hw
  have h2 : 0 ≤ cos (θ - t) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩
  have h3 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have e1 := aval_sub θ t x (y + h) x y
  have e2 := bval_sub θ t x (y + h) x y
  constructor <;> nlinarith [mul_nonneg hh h2, mul_nonneg hh h3]

/-- Points directly below the corner `q(t)` lie in the wedge `W(t)`. -/
theorem inWedge_below (h0 : 0 < θ) (h1 : θ < π / 2) {t y : ℝ} (ht : t ∈ Icc 0 θ)
    (hy : y < Q2 θ t) : InWedge θ t (Q1 θ t) y := by
  have hs := sin_pos_of_acute h0 h1
  have h2 : 0 < cos (θ - t) := cos_pos_of_mem_Ioo ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩
  have h3 : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have e1 := aval_sub θ t (Q1 θ t) y (Q1 θ t) (Q2 θ t)
  have e2 := bval_sub θ t (Q1 θ t) y (Q1 θ t) (Q2 θ t)
  rw [aval_Q_self hs.ne'] at e1
  rw [bval_Q_self] at e2
  have hd : 0 < Q2 θ t - y := by linarith
  constructor <;> nlinarith [mul_pos hd h2, mul_pos hd h3]

/-- For `θ ≤ φ*`, `e^{θ cot θ} ≥ 1 + 2 cos θ - cos² θ` (Lemma 8.6.1). -/
theorem exp_ge_of_le_φStar (h0 : 0 < θ) (h : θ ≤ φStar) :
    1 + 2 * cos θ - cos θ ^ 2 ≤ exp (cos θ / sin θ * θ) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt h φStar_lt_pi_div_two'
  have hc := cos_pos_of_acute h0 h1
  have hD : 2 ≤ PhiStar.D θ := by
    rw [← D_φStar]
    rcases eq_or_lt_of_le h with e | e
    · rw [e]
    · exact (PhiStar.D_strictAntiOn ⟨h0, h1⟩
        ⟨φStar_pos', φStar_lt_pi_div_two'⟩ e).le
  rw [PhiStar.D, PhiStar.w, mul_comm θ] at hD
  have : 2 * cos θ ≤ cos θ * cos θ + (exp (cos θ / sin θ * θ) - 1) := by
    have := mul_le_mul_of_nonneg_left hD hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this
    linarith
  nlinarith

end

end OnePhase

end AngledSofa
