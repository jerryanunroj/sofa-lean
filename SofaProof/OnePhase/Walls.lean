import SofaProof.OnePhase.Basic
import SofaProof.OnePhase.Calculus

/-!
# The one-phase cap: the contact arcs and the corner path stay inside the outer walls

Throughout `0 < θ < π / 2`.

* `F > 0` and `G > 0` on `[0, θ]`; `F` increases and `G` decreases.
* **The contact points lie in the cap** (Proposition 8.4.1): `c_α(u)` and `c_β(u)` lie inside
  every outer wall (`aval_Ca_nonpos`, `bval_Ca_nonpos`, `bval_Cb_nonpos`, `aval_Cb_nonpos`).
  Along `c_α` the projection on `u_α(t)` has derivative `(G / s) sin (t - u)`, so it is
  largest at `u = t`, where `c_α(t)` lies on the wall.
* **The height of the corner path** (Lemma 8.5.4): `0 ≤ q₂ ≤ 1`, because `q₂' = (G sin (θ - t)
  - F sin t) / s` changes sign at `θ / 2` and `q₂(θ / 2) ≤ 1` reduces to `e^{(θ / 2) cot θ}
  ≤ 1 + cos θ`.
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set

section

variable {θ : ℝ}

theorem sin_pos_of_acute (h0 : 0 < θ) (h1 : θ < π / 2) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

theorem cos_pos_of_acute (h0 : 0 < θ) (h1 : θ < π / 2) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

theorem sin_sq_lt_one (h0 : 0 < θ) (h1 : θ < π / 2) : sin θ ^ 2 < 1 := by
  have := cos_pos_of_acute h0 h1
  nlinarith [sin_sq_add_cos_sq θ]

theorem F_pos (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : 0 ≤ t) : 0 < F θ t := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have he : 1 ≤ exp (cos θ / sin θ * t) := one_le_exp (by positivity)
  exact div_pos (by linarith [sin_sq_lt_one h0 h1]) (by positivity)

theorem F_strictMono (h0 : 0 < θ) (h1 : θ < π / 2) : StrictMono (F θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  intro a b hab
  unfold F
  have : exp (cos θ / sin θ * a) < exp (cos θ / sin θ * b) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (by positivity))
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem G_pos (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ≤ θ) : 0 < G θ t :=
  F_pos h0 h1 (by linarith)

theorem G_strictAnti (h0 : 0 < θ) (h1 : θ < π / 2) : StrictAnti (G θ) :=
  fun a b hab => F_strictMono h0 h1 (by linarith)

/-! ## The contact arcs -/

theorem aval_Ca_self (θ t : ℝ) : aval θ t (Ca1 θ t) (Ca2 θ t) = 0 := by
  simp only [aval, Ca1, Ca2, Y1, Y2]
  ring

theorem hasDerivAt_aval_Ca (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t u : ℝ) :
    HasDerivAt (fun u => aval θ t (Ca1 θ u) (Ca2 θ u)) (G θ u * sin (t - u) / sin θ) u := by
  have h := (((hasDerivAt_Ca1 hs hc u).sub_const (Y1 θ t)).mul_const (sin (θ - t))).add
    (((hasDerivAt_Ca2 hs hc u).sub_const (Y2 θ t)).mul_const (cos (θ - t)))
  refine h.congr_deriv ?_
  rw [show t - u = (θ - u) - (θ - t) by ring, sin_sub (θ - u) (θ - t)]
  ring

theorem hasDerivAt_bval_Ca (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t u : ℝ) :
    HasDerivAt (fun u => bval θ t (Ca1 θ u) (Ca2 θ u)) (G θ u * sin (θ - u + t) / sin θ) u := by
  have h := ((((hasDerivAt_Ca1 hs hc u).sub_const (Y1 θ t)).mul_const (sin t)).neg).add
    (((hasDerivAt_Ca2 hs hc u).sub_const (Y2 θ t)).mul_const (cos t))
  refine h.congr_deriv ?_
  rw [sin_add (θ - u) t]
  ring

/-- **`c_α(u)` lies inside the outer wall with normal `u_α(t)`.** -/
theorem aval_Ca_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t u : ℝ} (ht : t ∈ Icc 0 θ)
    (hu : u ∈ Icc 0 θ) : aval θ t (Ca1 θ u) (Ca2 θ u) ≤ 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hd := hasDerivAt_aval_Ca hs.ne' hc.ne' t
  rcases le_total u t with hut | htu
  · have hmono := monotoneOn_Icc_of_hasDerivAt hd (a := 0) (b := t) fun x hx => by
      have := G_pos h0 h1 (t := x) (by linarith [hx.2, ht.2])
      have : 0 ≤ sin (t - x) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, ht.2, pi_pos])
      positivity
    have := hmono ⟨hu.1, hut⟩ ⟨ht.1, le_rfl⟩ hut
    simpa [aval_Ca_self] using this
  · have hanti := antitoneOn_Icc_of_hasDerivAt hd (a := t) (b := θ) fun x hx => by
      have hG := G_pos h0 h1 (t := x) hx.2.le
      have hsin : sin (t - x) ≤ 0 :=
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.1]) (by linarith [hx.2, ht.1, pi_pos])
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hG.le hsin) hs.le
    have := hanti ⟨le_rfl, ht.2⟩ ⟨htu, hu.2⟩ htu
    simpa [aval_Ca_self] using this

theorem Cb1_eq (θ u : ℝ) : Cb1 θ u = 2 * m θ - Ca1 θ (θ - u) := by
  have := Cb1_sub θ (θ - u); rwa [sub_sub_cancel] at this

theorem Cb2_eq (θ u : ℝ) : Cb2 θ u = Ca2 θ (θ - u) := by
  have := Cb2_sub θ (θ - u); rwa [sub_sub_cancel] at this

theorem mem_Icc_sub {t : ℝ} (ht : t ∈ Icc 0 θ) : θ - t ∈ Icc 0 θ :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **`c_β(u)` lies inside the outer wall with normal `u_β(t)`** (by reflection). -/
theorem bval_Cb_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t u : ℝ} (ht : t ∈ Icc 0 θ)
    (hu : u ∈ Icc 0 θ) : bval θ t (Cb1 θ u) (Cb2 θ u) ≤ 0 := by
  rw [bval_eq_aval, Cb1_eq, Cb2_eq, sub_sub_cancel]
  exact aval_Ca_nonpos h0 h1 (mem_Icc_sub ht) (mem_Icc_sub hu)

theorem Cb1_zero {θ : ℝ} (hc : cos θ ≠ 0) : Cb1 θ 0 = m θ - 1 / sin θ := by
  simp [Cb1, F_zero hc]

theorem Cb2_zero {θ : ℝ} (hc : cos θ ≠ 0) : Cb2 θ 0 = 1 := by
  simp [Cb2, F_zero hc]

/-- **`c_α(u)` lies inside the outer wall with normal `u_β(t)`**: along `c_α` the projection on
`u_β(t)` increases, up to `c_α(θ)`, the right end of the top edge of length `2 / s`, whose left
end `c_β(0)` lies inside the wall. -/
theorem bval_Ca_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t u : ℝ} (ht : t ∈ Icc 0 θ)
    (hu : u ∈ Icc 0 θ) : bval θ t (Ca1 θ u) (Ca2 θ u) ≤ 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hmono := monotoneOn_Icc_of_hasDerivAt (hasDerivAt_bval_Ca hs.ne' hc.ne' t)
    (a := 0) (b := θ) fun x hx => by
      have := G_pos h0 h1 (t := x) hx.2.le
      have : 0 ≤ sin (θ - x + t) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2, ht.1]) (by linarith [hx.1, ht.2, pi_pos])
      positivity
  have h := hmono hu ⟨h0.le, le_rfl⟩ hu.2
  have hb := bval_Cb_nonpos h0 h1 ht ⟨le_rfl, h0.le⟩
  simp only at h
  rw [Ca1_self hc.ne', Ca2_self hc.ne'] at h
  rw [Cb1_zero hc.ne', Cb2_zero hc.ne'] at hb
  have hsin : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have e : bval θ t (m θ + 1 / sin θ) 1 = bval θ t (m θ - 1 / sin θ) 1 - 2 / sin θ * sin t := by
    simp only [bval]; ring
  have : 0 ≤ 2 / sin θ * sin t := by positivity
  linarith

/-- **`c_β(u)` lies inside the outer wall with normal `u_α(t)`** (by reflection). -/
theorem aval_Cb_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t u : ℝ} (ht : t ∈ Icc 0 θ)
    (hu : u ∈ Icc 0 θ) : aval θ t (Cb1 θ u) (Cb2 θ u) ≤ 0 := by
  rw [aval_eq_bval, Cb1_eq, Cb2_eq, sub_sub_cancel]
  exact bval_Ca_nonpos h0 h1 (mem_Icc_sub ht) (mem_Icc_sub hu)

theorem Ca2_strictMonoOn (h0 : 0 < θ) (h1 : θ < π / 2) : StrictMonoOn (Ca2 θ) (Icc 0 θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine strictMonoOn_Icc_of_hasDerivAt (hasDerivAt_Ca2 hs.ne' hc.ne') fun x hx => ?_
  have := G_pos h0 h1 (t := x) hx.2.le
  have : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
  positivity

theorem Ca2_mem_Icc (h0 : 0 < θ) (h1 : θ < π / 2) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    Ca2 θ u ∈ Icc 0 1 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hm := (Ca2_strictMonoOn h0 h1).monotoneOn
  refine ⟨?_, ?_⟩
  · have := hm ⟨le_rfl, h0.le⟩ hu hu.1
    rwa [Ca2_zero hs.ne'] at this
  · have := hm hu ⟨h0.le, le_rfl⟩ hu.2
    rwa [Ca2_self hc.ne'] at this

theorem inCap_Ca (h0 : 0 < θ) (h1 : θ < π / 2) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    InCap θ (Ca1 θ u) (Ca2 θ u) :=
  ⟨(Ca2_mem_Icc h0 h1 hu).1, (Ca2_mem_Icc h0 h1 hu).2,
    fun _ ht => ⟨aval_Ca_nonpos h0 h1 ht hu, bval_Ca_nonpos h0 h1 ht hu⟩⟩

theorem inCap_Cb (h0 : 0 < θ) (h1 : θ < π / 2) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    InCap θ (Cb1 θ u) (Cb2 θ u) := by
  have h2 := Ca2_mem_Icc h0 h1 (mem_Icc_sub hu)
  rw [← Cb2_eq] at h2
  exact ⟨h2.1, h2.2, fun _ ht => ⟨aval_Cb_nonpos h0 h1 ht hu, bval_Cb_nonpos h0 h1 ht hu⟩⟩

/-! ## The height of the corner path (Lemma 8.5.4) -/

/-- `e^{(θ / 2) cot θ} ≤ 1 + cos θ`: from `θ / 2 ≤ tan (θ / 2) = sin θ / (1 + cos θ)` and
`e^x ≤ 1 / (1 - x)`. -/
theorem exp_half_le (h0 : 0 < θ) (h1 : θ < π / 2) :
    exp (cos θ / sin θ * (θ / 2)) ≤ 1 + cos θ := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have ht : θ / 2 ≤ tan (θ / 2) := le_tan (by linarith) (by linarith)
  rw [tan_half_eq hs.ne', le_div_iff₀ hs] at ht
  have hsc := sin_sq_add_cos_sq θ
  -- `θ (1 + c) ≤ 2 s`
  have h2 : θ * (1 + cos θ) ≤ 2 * sin θ := by
    have h3 : θ / 2 * sin θ * (1 + cos θ) ≤ (1 - cos θ) * (1 + cos θ) :=
      mul_le_mul_of_nonneg_right ht (by linarith)
    nlinarith
  set x := cos θ / sin θ * (θ / 2) with hx
  have hx1 : x * (1 + cos θ) ≤ cos θ := by
    rw [hx, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hxlt : x < 1 := by nlinarith
  have he : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have he2 : exp x * (1 - x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left he (exp_pos x).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  nlinarith

theorem hasDerivAt_Q2' (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Q2 θ) ((G θ t * sin (θ - t) - F θ t * sin t) / sin θ) t :=
  hasDerivAt_Q2 hs hc t

theorem Q2_monotoneOn (h0 : 0 < θ) (h1 : θ < π / 2) : MonotoneOn (Q2 θ) (Icc 0 (θ / 2)) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine monotoneOn_Icc_of_hasDerivAt (hasDerivAt_Q2 hs.ne' hc.ne') fun x hx => ?_
  have hFG : F θ x ≤ G θ x := (F_strictMono h0 h1).monotone (by linarith [hx.2])
  have hsin : sin x ≤ sin (θ - x) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (by linarith [hx.1])
      (by linarith [hx.2])
  have hsin0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_pos])
  have hG := G_pos h0 h1 (t := x) (by linarith [hx.2])
  have := mul_le_mul hFG hsin hsin0 hG.le
  exact div_nonneg (by linarith) hs.le

theorem Q2_antitoneOn (h0 : 0 < θ) (h1 : θ < π / 2) : AntitoneOn (Q2 θ) (Icc (θ / 2) θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine antitoneOn_Icc_of_hasDerivAt (hasDerivAt_Q2 hs.ne' hc.ne') fun x hx => ?_
  have hFG : G θ x ≤ F θ x := (F_strictMono h0 h1).monotone (by linarith [hx.1])
  have hsin : sin (θ - x) ≤ sin x :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2, pi_pos]) (by linarith [hx.2])
      (by linarith [hx.1])
  have hsin0 : 0 ≤ sin (θ - x) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
  have hF := F_pos h0 h1 (t := x) (by linarith [hx.1])
  have := mul_le_mul hFG hsin hsin0 hF.le
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le

theorem Q2_half_le (h0 : 0 < θ) (h1 : θ < π / 2) : Q2 θ (θ / 2) ≤ 1 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hh0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hh1 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := sin_eq_half θ
  have hA : (F θ (θ / 2) - cos θ / sin θ) * sin θ ≤ 1 := by
    have he := exp_half_le h0 h1
    have : (F θ (θ / 2) - cos θ / sin θ) * sin θ = (exp (cos θ / sin θ * (θ / 2)) - 1) / cos θ := by
      rw [F]
      field_simp
      linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ
    rw [this, div_le_one hc]
    linarith
  have hsub : θ - θ / 2 = θ / 2 := by ring
  have key : cos (θ / 2) + tan (θ / 2) * sin (θ / 2) = 1 / cos (θ / 2) := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination sin_sq_add_cos_sq (θ / 2)
  rw [Q2, Y2, G, hsub, key]
  have : 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) ≤ 1 / cos (θ / 2) := by
    rw [le_div_iff₀ hh0]
    have e : 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) * cos (θ / 2) =
        (F θ (θ / 2) - cos θ / sin θ) * sin θ := by
      rw [hsθ]; ring
    linarith
  linarith

theorem Q2_nonneg (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ Q2 θ t := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rcases le_total t (θ / 2) with h | h
  · have := Q2_monotoneOn h0 h1 ⟨le_rfl, by linarith⟩ ⟨ht.1, h⟩ ht.1
    rwa [Q2_zero hc.ne'] at this
  · have := Q2_antitoneOn h0 h1 ⟨h, ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2
    rwa [Q2_self hs.ne' hc.ne'] at this

theorem Q2_le_one (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) : Q2 θ t ≤ 1 := by
  refine le_trans ?_ (Q2_half_le h0 h1)
  rcases le_total t (θ / 2) with h | h
  · exact Q2_monotoneOn h0 h1 ⟨ht.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact Q2_antitoneOn h0 h1 ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h

/-! ## The corner path lies in the cap (Lemma 8.5.4) -/

/-- `q - c_α = u_α - F v_α`, first coordinate. -/
theorem Q1_sub_Ca1 (hs : sin θ ≠ 0) (t : ℝ) :
    Q1 θ t - Ca1 θ t = -sin (θ - t) - F θ t * cos (θ - t) := by
  simp only [Q1, Ca1, Y1, tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination cos t * sin_sq_add_cos_sq θ

/-- `q - c_α = u_α - F v_α`, second coordinate. -/
theorem Q2_sub_Ca2 (hs : sin θ ≠ 0) (t : ℝ) :
    Q2 θ t - Ca2 θ t = -cos (θ - t) + F θ t * sin (θ - t) := by
  simp only [Q2, Ca2, Y2, tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination sin t * sin_sq_add_cos_sq θ

theorem aval_sub (θ t x y x' y' : ℝ) :
    aval θ t x y - aval θ t x' y' = (x - x') * sin (θ - t) + (y - y') * cos (θ - t) := by
  simp only [aval]; ring

theorem bval_sub (θ t x y x' y' : ℝ) :
    bval θ t x y - bval θ t x' y' = -((x - x') * sin t) + (y - y') * cos t := by
  simp only [bval]; ring

/-- `(q(t) - y(t')) · u_α(t') = (c_α(t) - y(t')) · u_α(t') - cos (t' - t) + F(t) sin (t' - t)`. -/
theorem aval_Q_eq (hs : sin θ ≠ 0) (t t' : ℝ) :
    aval θ t' (Q1 θ t) (Q2 θ t) =
      aval θ t' (Ca1 θ t) (Ca2 θ t) - cos (t' - t) + F θ t * sin (t' - t) := by
  have h := aval_sub θ t' (Q1 θ t) (Q2 θ t) (Ca1 θ t) (Ca2 θ t)
  rw [Q1_sub_Ca1 hs, Q2_sub_Ca2 hs] at h
  rw [show t' - t = (θ - t) - (θ - t') by ring, cos_sub (θ - t) (θ - t'),
    sin_sub (θ - t) (θ - t')]
  linear_combination h

/-- The clearance of `c_α(t)` from the wall at time `t + r` as an integral:
`(y(t + r) - c_α(t)) · u_α(t + r) = ∫₀ʳ (G(t + x) / s) sin (r - x) dx`. -/
theorem neg_aval_Ca_eq_integral (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t r : ℝ) :
    -aval θ (t + r) (Ca1 θ t) (Ca2 θ t) =
      ∫ x in (0 : ℝ)..r, G θ (t + x) * sin (r - x) / sin θ := by
  have hd := hasDerivAt_aval_Ca hs hc (t + r)
  have hcont : Continuous fun x => G θ x * sin (t + r - x) / sin θ := by
    have := continuous_G θ; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + r)
    (fun x _ => hd x) (hcont.intervalIntegrable _ _)
  rw [aval_Ca_self] at hftc
  have hshift := intervalIntegral.integral_comp_add_left
    (fun x => G θ x * sin (t + r - x) / sin θ) t (a := 0) (b := r)
  simp only [add_zero] at hshift
  rw [show (fun x => G θ (t + x) * sin (r - x) / sin θ) =
      fun x => G θ (t + x) * sin (t + r - (t + x)) / sin θ by
    funext x; congr 3; ring, hshift, hftc]
  ring

/-- **The corner path stays inside the walls with normal `u_α`** (Lemma 8.5.4). -/
theorem aval_Q_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) : aval θ t' (Q1 θ t) (Q2 θ t) ≤ 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rw [aval_Q_eq hs.ne']
  rcases le_total t' t with h | h
  · -- the wall of an earlier time
    have h2 := aval_Ca_nonpos h0 h1 ht' ht
    have h3 : 0 ≤ cos (t' - t) := cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.2, ht'.1, pi_pos], by linarith [pi_pos]⟩
    have h4 : sin (t' - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith [ht.2, ht'.1, pi_pos])
    have h5 := F_pos h0 h1 ht.1
    nlinarith
  · -- the wall of a later time: compare with the time `θ`
    set r := t' - t with hr
    have hr0 : 0 ≤ r := by linarith
    have hrθ : r ≤ θ := by linarith [ht.1, ht'.2]
    have htr : t ≤ θ - r := by linarith [ht'.2]
    have hsinr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [pi_pos])
    have hI : (∫ x in (0 : ℝ)..r, G θ ((θ - r) + x) * sin (r - x) / sin θ) ≤
        ∫ x in (0 : ℝ)..r, G θ (t + x) * sin (r - x) / sin θ := by
      have hcont : ∀ a, Continuous fun x => G θ (a + x) * sin (r - x) / sin θ := fun a => by
        have := continuous_G θ; fun_prop
      refine intervalIntegral.integral_mono_on hr0 ((hcont _).intervalIntegrable _ _)
        ((hcont _).intervalIntegrable _ _) fun x hx => ?_
      have hG : G θ ((θ - r) + x) ≤ G θ (t + x) :=
        (G_strictAnti h0 h1).antitone (by linarith)
      have hsx : 0 ≤ sin (r - x) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hsx) hs.le
    have hF : F θ t * sin r ≤ F θ (θ - r) * sin r :=
      mul_le_mul_of_nonneg_right ((F_strictMono h0 h1).monotone htr) hsinr
    have e1 := neg_aval_Ca_eq_integral hs.ne' hc.ne' t r
    have e2 := neg_aval_Ca_eq_integral hs.ne' hc.ne' (θ - r) r
    rw [show t + r = t' by ring] at e1
    rw [show θ - r + r = θ by ring] at e2
    -- at time `θ` the wall is the ceiling `y = 1`
    have e3 := aval_Q_eq hs.ne' (θ - r) θ
    rw [show θ - (θ - r) = r by ring] at e3
    have hQ := Q2_le_one h0 h1 (t := θ - r) ⟨by linarith, by linarith⟩
    have e4 : aval θ θ (Q1 θ (θ - r)) (Q2 θ (θ - r)) = Q2 θ (θ - r) - 1 := by
      simp [aval, Y2_self hc.ne']
    linarith

/-- **The corner path stays inside the walls with normal `u_β`** (by reflection). -/
theorem bval_Q_nonpos (h0 : 0 < θ) (h1 : θ < π / 2) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) : bval θ t' (Q1 θ t) (Q2 θ t) ≤ 0 := by
  have hs := sin_pos_of_acute h0 h1
  have e1 := Q1_sub hs.ne' t
  have e2 := Q2_sub hs.ne' t
  rw [bval_eq_aval, ← e1, ← e2]
  exact aval_Q_nonpos h0 h1 (mem_Icc_sub ht) (mem_Icc_sub ht')

/-- **The corner path lies in the cap** (Lemma 8.5.4). -/
theorem inCap_Q (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    InCap θ (Q1 θ t) (Q2 θ t) :=
  ⟨Q2_nonneg h0 h1 ht, Q2_le_one h0 h1 ht,
    fun _ ht' => ⟨aval_Q_nonpos h0 h1 ht ht', bval_Q_nonpos h0 h1 ht ht'⟩⟩

end

end OnePhase

end AngledSofa
