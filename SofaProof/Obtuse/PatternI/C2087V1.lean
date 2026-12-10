import SofaProof.Obtuse.PatternI.C2087L2
import SofaProof.Obtuse.PatternI.C2076Floor
import SofaProof.Obtuse.PatternI.C2076Lem2074

/-!
# Lemma 20.8.2, the quantitative part: a component of `{q₂ < 0}` adjoining `0`

On a component `(0, r)` of `{q₂ < 0}` the two contacts are fixed, at heights `0` (the `α`
contact) and `1` (the `β` contact). In the proof of Lemma 20.8.2 the gap is then `w − b*(t)`
with `b*(t) = sec(δ − t) + tan(t/2)`, `δ = θ − π/2`, and `w = b*(r)`.

* `C2087V.gap_eq`: `s q₂(t) = sin t sin(θ − t) (b*(r) − b*(t))` on `(0, r]`;
* `C2087V.comp_core`: `r ≤ δ − δ*`, and `−G < 1 − s` on `[0, r]`.

The bound at zero uses the floor-width step `w ≥ L(δ)` and (20.10). The bound at the return
uses `−sG(r) = tan(r/2)` and the slope condition at `δ*` (Lemma 20.7.4). Between the endpoints
the printed proof uses convexity of `−G`. Here the same conclusion comes from the closed form
`−s²G(t) = (1 + h) + (s − wh) sin t − (h + ws) cos t`, a constant plus a sinusoid, which
interpolates between its endpoint values with weights `sin(r − t)/sin r` and `sin t/sin r`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2087V

open Real Set

/-- `b*(x) = 1/sin(θ − x) + (1 − cos x)/sin x`, i.e. `sec(δ − x) + tan(x/2)` with
`δ = θ − π/2`. -/
def bst (θ x : ℝ) : ℝ := 1 / sin (θ - x) + (1 - cos x) / sin x

lemma tanHalf {x : ℝ} (h0 : 0 < x) (h1 : x < π) : (1 - cos x) / sin x = tan (x / 2) := by
  have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1
  have e1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    have h := sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h; exact h
  have e2 : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h := cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [sin_sq_add_cos_sq (x / 2)]
  rw [tan_eq_sin_div_cos, div_eq_div_iff hsx.ne' hc.ne', e1, e2]
  ring

lemma sin_sub_eq {θ x : ℝ} : sin (θ - x) = cos (θ - π / 2 - x) := by
  rw [show θ - x = (θ - π / 2 - x) + π / 2 by ring, sin_add_pi_div_two]

lemma bst_eq {θ δ x : ℝ} (hδ : δ = θ - π / 2) (h0 : 0 < x) (h1 : x < π) :
    bst θ x = 1 / cos (δ - x) + tan (x / 2) := by
  rw [bst, tanHalf h0 h1, sin_sub_eq, hδ]

lemma hasDerivAt_bst {θ x : ℝ} (h1 : sin x ≠ 0) (h2 : sin (θ - x) ≠ 0) :
    HasDerivAt (bst θ) (cos (θ - x) / sin (θ - x) ^ 2 + (1 - cos x) / sin x ^ 2) x := by
  have a : HasDerivAt (fun y => sin (θ - y)) (cos (θ - x) * -1) x :=
    (hasDerivAt_sin (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
  have b := (hasDerivAt_const x (1 : ℝ)).div a h2
  have c := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).div (hasDerivAt_sin x) h1
  have := b.add c
  refine this.congr_deriv ?_
  have e : (0 - -sin x) * sin x - (1 - cos x) * cos x = 1 - cos x := by
    linear_combination sin_sq_add_cos_sq x
  simp only [Pi.sub_apply]
  rw [e]; ring

/-- `tan b − tan a > b − a` for `0 ≤ a < b < π/2`. -/
lemma tan_sub_gt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < π / 2) :
    b - a < tan b - tan a := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun y => tan y - y) (1 / cos x ^ 2 - 1) x := by
    intro x hx
    have hc : cos x ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by
      linarith [hx.2]⟩).ne'
    exact (hasDerivAt_tan hc).sub (hasDerivAt_id' x)
  have hmono : StrictMonoOn (fun y => tan y - y) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    have hc1 : cos x < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hx.2, pi_pos])
        (by linarith [hx.1])
    rw [sub_pos, lt_div_iff₀ (by positivity), one_mul]
    nlinarith
  have := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  simp only at this
  linarith

/-- **The gap on a component adjoining `0`** (proof of Lemma 20.8.2): with both contacts fixed
at heights `0` and `1`, `s q₂(t) = sin t sin(θ − t) (b*(r) − b*(t))` on `(0, r]`. -/
theorem gap_eq {θ r : ℝ} {F G q : ℝ → ℝ} (hθπ : θ < π) (hrθ : r < θ)
    (hA : ∀ t ∈ Icc 0 r, sin θ * G t * sin t = q t - 1 + cos t)
    (hB : ∀ t ∈ Icc 0 r, sin θ * F t * sin (θ - t) = q t + cos (θ - t))
    (hqD : ∀ t ∈ Ioo 0 r, HasDerivAt q (G t * sin (θ - t) - F t * sin t) t)
    (hqc : ContinuousOn q (Icc 0 r)) (hqr : q r = 0) :
    ∀ t ∈ Ioc 0 r, sin θ * q t = sin t * sin (θ - t) * (bst θ r - bst θ t) := by
  have hpos : ∀ x ∈ Ioc 0 r, 0 < sin x ∧ 0 < sin (θ - x) := fun x hx =>
    ⟨sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])⟩
  set γ : ℝ → ℝ := fun x => sin θ * q x / (sin x * sin (θ - x)) + bst θ x with hγ
  have hγc : ContinuousOn γ (Ioc 0 r) := by
    refine ContinuousOn.add ?_ ?_
    · refine ((hqc.mono Ioc_subset_Icc_self).const_smul (sin θ)).div ?_ ?_
      · exact (continuous_sin.mul (continuous_sin.comp
          (continuous_const.sub continuous_id))).continuousOn
      · intro x hx; exact (mul_pos (hpos x hx).1 (hpos x hx).2).ne'
    · intro x hx
      exact (hasDerivAt_bst (hpos x hx).1.ne' (hpos x hx).2.ne').continuousAt.continuousWithinAt
  have hγd : ∀ x ∈ Ioo 0 r, HasDerivAt γ 0 x := by
    intro x hx
    obtain ⟨hsx, hsT⟩ := hpos x ⟨hx.1, hx.2.le⟩
    have hxI : x ∈ Icc 0 r := ⟨hx.1.le, hx.2.le⟩
    have hq := hqD x hx
    have hsT' : HasDerivAt (fun y => sin (θ - y)) (cos (θ - x) * -1) x :=
      (hasDerivAt_sin (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    have hden := (hasDerivAt_sin x).mul hsT'
    have hall := ((hq.const_mul (sin θ)).div hden (mul_pos hsx hsT).ne').add
      (hasDerivAt_bst (θ := θ) hsx.ne' hsT.ne')
    refine hall.congr_deriv ?_
    simp only [Pi.mul_apply]
    have key := C2087L.gap_alg (sin θ) (q x) (G x) (F x) (sin x) (cos x)
      (sin (θ - x)) (cos (θ - x)) 0 1 (C2071.sin_eq_split θ x)
      (by have := hA x hxI; linarith) (by have := hB x hxI; linarith)
      (sin_sq_add_cos_sq x) (sin_sq_add_cos_sq (θ - x))
    have hrhs : C2087L.gapD θ 0 1 x =
        ((0 - cos (θ - x)) * sin x ^ 2 + (cos x - 1) * sin (θ - x) ^ 2) /
          (sin x ^ 2 * sin (θ - x) ^ 2) := by
      unfold C2087L.gapD C2087L.psiK
      field_simp
      ring
    have hsum : C2087L.gapD θ 0 1 x +
        (cos (θ - x) / sin (θ - x) ^ 2 + (1 - cos x) / sin x ^ 2) = 0 := by
      unfold C2087L.gapD C2087L.psiK; ring
    have e : (sin θ * (G x * sin (θ - x) - F x * sin x) * (sin x * sin (θ - x)) -
        sin θ * q x * (cos x * sin (θ - x) + sin x * (cos (θ - x) * -1))) /
          (sin x * sin (θ - x)) ^ 2 = C2087L.gapD θ 0 1 x := by
      rw [hrhs, div_eq_div_iff (pow_pos (mul_pos hsx hsT) 2).ne'
        (mul_pos (pow_pos hsx 2) (pow_pos hsT 2)).ne']
      linear_combination key
    rw [e]; linarith
  intro t ht
  obtain ⟨hst, hsT⟩ := hpos t ht
  have hγt : γ t = γ r := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope γ (fun _ => (0 : ℝ)) h
      (hγc.mono (Icc_subset_Ioc_iff h.le |>.2 ⟨ht.1, le_rfl⟩))
      (fun x hx => hγd x ⟨ht.1.trans hx.1, hx.2⟩)
    have : γ r - γ t = 0 := by
      have h2 : r - t ≠ 0 := by linarith
      field_simp at hcd; linarith
    linarith
  have hγr : γ r = bst θ r := by simp only [hγ, hqr, mul_zero, zero_div, zero_add]
  rw [hγr] at hγt
  simp only [hγ] at hγt
  have hden : 0 < sin t * sin (θ - t) := mul_pos hst hsT
  field_simp at hγt
  linarith

/-- The closed form of the arm on a component `(0, r)` (proof of Lemma 20.8.2): with
`w = b*(r)`, `−s²G(t) = (1 − cos θ) + (s + w cos θ) sin t − (w s − cos θ) cos t` on `[0, r]`. -/
theorem closed_form {θ r : ℝ} {F G q : ℝ → ℝ} (hθπ : θ < π) (hr0 : 0 < r) (hrθ : r < θ)
    (hA : ∀ t ∈ Icc 0 r, sin θ * G t * sin t = q t - 1 + cos t)
    (hB : ∀ t ∈ Icc 0 r, sin θ * F t * sin (θ - t) = q t + cos (θ - t))
    (hqD : ∀ t ∈ Ioo 0 r, HasDerivAt q (G t * sin (θ - t) - F t * sin t) t)
    (hqc : ContinuousOn q (Icc 0 r)) (hGc : ContinuousOn G (Icc 0 r)) (hqr : q r = 0) :
    ∀ t ∈ Icc 0 r, -(sin θ ^ 2 * G t) = (1 - cos θ) + (sin θ + bst θ r * cos θ) * sin t -
      (-cos θ + bst θ r * sin θ) * cos t := by
  have hgap := gap_eq hθπ hrθ hA hB hqD hqc hqr
  have hIoc : EqOn (fun t => -(sin θ ^ 2 * G t)) (fun t => (1 - cos θ) +
      (sin θ + bst θ r * cos θ) * sin t - (-cos θ + bst θ r * sin θ) * cos t) (Ioc 0 r) := by
    intro t ht
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have hsT : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
    have hb : bst θ t = 1 / sin (θ - t) + (1 - cos t) / sin t := rfl
    have E2 : sin θ * q t = sin t * sin (θ - t) * bst θ r - sin t - sin (θ - t) * (1 - cos t) := by
      rw [hgap t ht, hb]; field_simp; ring
    have E1 := hA t (Ioc_subset_Icc_self ht)
    have E3 : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
    simp only
    apply mul_right_cancel₀ hst.ne'
    linear_combination (-sin θ) * E1 - E2 - (sin t * bst θ r - (1 - cos t)) * E3 -
      sin θ * sin_sq_add_cos_sq t
  refine hIoc.of_subset_closure (continuousOn_const.mul hGc).neg
    (Continuous.continuousOn (by fun_prop)) Ioc_subset_Icc_self ?_
  rw [closure_Ioc hr0.ne]

/-- Interpolation for `A sin t − B cos t` on `[0, r]`: below `N < 0` at both ends implies below
`N` throughout. -/
lemma interp {A B r N t : ℝ} (hr0 : 0 < r) (hrπ : r < π) (ht : t ∈ Icc 0 r) (hN : N < 0)
    (h0 : -B < N) (hr : A * sin r - B * cos r < N) : A * sin t - B * cos t < N := by
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr0 hrπ
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
  have hsrt : 0 ≤ sin (r - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hid : (A * sin t - B * cos t) * sin r =
      (-B) * sin (r - t) + (A * sin r - B * cos r) * sin t := by
    rw [sin_sub]; ring
  have hsum : sin r ≤ sin (r - t) + sin t := by
    have e := sin_add (r - t) t
    rw [show r - t + t = r by ring] at e
    nlinarith [mul_nonneg hsrt (sub_nonneg.2 (cos_le_one t)),
      mul_nonneg hst (sub_nonneg.2 (cos_le_one (r - t)))]
  have h3 : N * (sin (r - t) + sin t) ≤ N * sin r := mul_le_mul_of_nonpos_left hsum hN.le
  have key : (A * sin t - B * cos t) * sin r < N * sin r := by
    rw [hid]
    rcases hsrt.eq_or_lt with ha | ha
    · have hb : 0 < sin t := by linarith
      have h2 := mul_lt_mul_of_pos_right hr hb
      rw [← ha] at h3 ⊢
      linarith
    · have h1 := mul_lt_mul_of_pos_right h0 ha
      have h2 := mul_le_mul_of_nonneg_right hr.le hst
      linarith
  exact lt_of_mul_lt_mul_right key hsr.le

/-- `b*` is not minimized too late (proof of Lemma 20.8.2): if `b*(r) < b*(t)` for all
`t ∈ (0, r)`, then `r ≤ δ − δ*`. The slope of `sec` at `δ*` is `1/2` (Lemma 20.7.4). -/
theorem r_le {θ r : ℝ} (hθ : π / 2 < θ) (hθπ : θ < π) (hr0 : 0 < r) (hrθ : r < θ)
    (hlt : ∀ t ∈ Ioo 0 r, bst θ r < bst θ t) : r ≤ θ - π / 2 - C2076.δstar := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ - π / 2 := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < π / 2 := by linarith
  have hrδ : r ≤ δ := by
    by_contra hc
    rw [not_le] at hc
    have h1 := hlt ((δ + r) / 2) ⟨by linarith, by linarith⟩
    rw [bst_eq hδ hr0 (by linarith), bst_eq hδ (by linarith) (by linarith)] at h1
    have hc0 : 0 < cos (δ - r) := by
      rw [← cos_neg]; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc1 : cos (δ - r) < cos (δ - (δ + r) / 2) := by
      rw [← cos_neg (δ - r), ← cos_neg (δ - (δ + r) / 2)]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h2 := one_div_lt_one_div_of_lt hc0 hc1
    have h3 := tan_sub_gt (a := (δ + r) / 2 / 2) (b := r / 2) (by linarith) (by linarith)
      (by linarith)
    linarith
  by_contra hc
  rw [not_le] at hc
  have ha0 : (0 : ℝ) ≤ max 0 (δ - C2076.δstar) := le_max_left _ _
  have ha1 : δ - C2076.δstar ≤ max 0 (δ - C2076.δstar) := le_max_right _ _
  have har : max 0 (δ - C2076.δstar) < r := max_lt hr0 hc
  obtain ⟨t, ht⟩ : ∃ t, t = (max 0 (δ - C2076.δstar) + r) / 2 := ⟨_, rfl⟩
  have h1 := hlt t ⟨by linarith, by linarith⟩
  rw [bst_eq hδ hr0 (by linarith), bst_eq hδ (by linarith) (by linarith)] at h1
  have htg := C2076.L2074.tangent (y := δ - t) (r := δ - r) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hkk := C2076.L2074.kk_le (r := δ - t) (r' := C2076.δstar) (by linarith) (by linarith)
    C2076.L2074.δstar_lt
  rw [C2076.L2074.kk_δstar] at hkk
  have htan := tan_sub_gt (a := t / 2) (b := r / 2) (by linarith) (by linarith) (by linarith)
  have hm := mul_nonneg (sub_nonneg.2 hkk) (show (0 : ℝ) ≤ r - t by linarith)
  nlinarith

/-- The bound at `t = 0` (proof of Lemma 20.8.2): `1 − b*(r) s < s²(1 − s)`, from the
floor-width step `b*(r) ≥ L(δ)` and (20.10). -/
theorem start_bound {θ r : ℝ} (hθ : π / 2 < θ) (hθπ : θ < π) (hh : -cos θ < √3 - 1)
    (hr0 : 0 < r) (hrδ : r ≤ θ - π / 2) :
    1 - bst θ r * sin θ < sin θ ^ 2 * (1 - sin θ) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ - π / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < π / 2 := by linarith
  have hsδ : sin δ = -cos θ := by rw [hδ, sin_sub_pi_div_two]
  have hcδ : cos δ = sin θ := by rw [hδ, cos_sub_pi_div_two]
  have hs3 : sin δ < √3 - 1 := by rw [hsδ]; exact hh
  have hL := C2076.Floor.lfun_le_of_bstar_le hδ0 hδ1
    ⟨r, ⟨hr0.le, by linarith⟩, (bst_eq hδ hr0 (by linarith [pi_pos])).symm.le⟩
  have hi := C2076.L2074.ineq2010 hδ0 hδ1 hs3
  rw [hsδ, hcδ] at hi
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc0 : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [pi_pos])
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have h3 : √3 < 1.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hw : 1 + 3 / 4 * (-cos θ) * (1 / sin θ - 1) < bst θ r := by linarith
  have hw' : sin θ + 3 / 4 * (-cos θ) * (1 - sin θ) < bst θ r * sin θ := by
    have h := mul_lt_mul_of_pos_right hw hs0
    have e : (1 + 3 / 4 * (-cos θ) * (1 / sin θ - 1)) * sin θ =
        sin θ + 3 / 4 * (-cos θ) * (1 - sin θ) := by field_simp
    linarith
  have hq : 0 ≤ 3 / 4 * (-cos θ) - cos θ ^ 2 := by nlinarith
  have hm := mul_nonneg (sub_nonneg.2 hs1) hq
  have hpy : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [hpy]
  nlinarith

/-- The bound at the return `t = r` (proof of Lemma 20.8.2): `1 − cos r < s(1 − s) sin r`, from
`r ≤ δ − δ*`, `sin δ* = √2 − 1`, `cos² δ* = 2√2 − 2` and `s > 2/3` (Lemma 20.7.4). -/
theorem ret_bound {θ r : ℝ} (hθ : π / 2 < θ) (hθπ : θ < π) (hh : -cos θ < √3 - 1)
    (hr0 : 0 < r) (hr : r ≤ θ - π / 2 - C2076.δstar) :
    1 - cos r < sin θ * (1 - sin θ) * sin r := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ - π / 2 := ⟨_, rfl⟩
  rw [← hδ] at hr
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < π / 2 := by linarith
  have hsδ : sin δ = -cos θ := by rw [hδ, sin_sub_pi_div_two]
  have hcδ : cos δ = sin θ := by rw [hδ, cos_sub_pi_div_two]
  have hs3 : sin δ < √3 - 1 := by rw [hsδ]; exact hh
  have hcg := C2076.L2074.cos_gt hδ0 hδ1 hs3
  have hhalf := C2076.L2074.half_lt hδ0 hδ1 hs3
  rw [hcδ] at hcg
  have hs0 : 0 < sin θ := by linarith
  have hd0 := C2076.L2074.δstar_pos
  have hd1 := C2076.L2074.δstar_lt
  have hrs : r ≤ C2076.δstar := by linarith
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr0 (by linarith [pi_pos])
  have hk : √2 - 1 ≤ sin (δ - r) := by
    rw [← C2076.L2074.sin_δstar]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have h1s : 2 * sin r * sin (δ - r) ≤ 1 - sin θ := by
    have e1 := cos_add r (δ - r)
    rw [show r + (δ - r) = δ by ring, hcδ] at e1
    have e2 := cos_sub r (δ - r)
    have := cos_le_one (r - (δ - r))
    linarith
  have hcd0 : 0 < cos C2076.δstar := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd1⟩
  have hcr : 2 * √2 - 2 ≤ cos r := by
    have h1 : cos C2076.δstar ≤ cos r :=
      cos_le_cos_of_nonneg_of_le_pi hr0.le (by linarith [pi_pos]) hrs
    have h2 := C2076.L2074.cos_sq_δstar
    nlinarith [cos_le_one C2076.δstar]
  have hcr1 : cos r < 1 := by nlinarith [sin_sq_add_cos_sq r, cos_le_one r, mul_pos hsr hsr]
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2 := C2076.L2074.sqrt2_lt
  have hs2' := C2076.L2074.one_lt_sqrt2
  have hA0 : (√2 - 1) * (2 * √2 - 1) ≤ (√2 - 1) * (1 + cos r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hA : 0.755 < (√2 - 1) * (1 + cos r) := by nlinarith
  have hB : 1 < 2 * sin θ * ((√2 - 1) * (1 + cos r)) := by nlinarith
  have hC : 2 * sin r * (√2 - 1) ≤ 1 - sin θ := by
    have := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * sin r by linarith)
    linarith
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hs0.le) hsr.le
  have e : sin r ^ 2 = 1 - cos r ^ 2 := by linarith [sin_sq_add_cos_sq r]
  have hD' : sin θ * (2 * (1 - cos r ^ 2) * (√2 - 1)) ≤ sin θ * (1 - sin θ) * sin r := by
    rw [show sin θ * (2 * sin r * (√2 - 1)) * sin r = sin θ * (2 * sin r ^ 2 * (√2 - 1)) by ring,
      e] at hD
    exact hD
  have hE : (1 - cos r) * 1 < (1 - cos r) * (2 * sin θ * ((√2 - 1) * (1 + cos r))) :=
    mul_lt_mul_of_pos_left hB (by linarith)
  linarith

/-- **A component of `{q₂ < 0}` adjoining `0`** (proof of Lemma 20.8.2). On `(0, r)` with
`q₂(r) = 0`, both contacts are fixed, the return happens by `r ≤ δ − δ*`, and the arm satisfies
`−G < 1 − s` on `[0, r]`. -/
theorem comp_core {θ r : ℝ} {F G q : ℝ → ℝ} (hθ : π / 2 < θ) (hθπ : θ < π)
    (hh : -cos θ < √3 - 1) (hr0 : 0 < r) (hrθ : r < θ)
    (hA : ∀ t ∈ Icc 0 r, sin θ * G t * sin t = q t - 1 + cos t)
    (hB : ∀ t ∈ Icc 0 r, sin θ * F t * sin (θ - t) = q t + cos (θ - t))
    (hqD : ∀ t ∈ Ioo 0 r, HasDerivAt q (G t * sin (θ - t) - F t * sin t) t)
    (hqc : ContinuousOn q (Icc 0 r)) (hGc : ContinuousOn G (Icc 0 r))
    (hneg : ∀ t ∈ Ioo 0 r, q t < 0) (hqr : q r = 0) :
    r ≤ θ - π / 2 - C2076.δstar ∧ ∀ t ∈ Icc 0 r, -G t < 1 - sin θ := by
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc0 : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [pi_pos])
  have hgap := gap_eq hθπ hrθ hA hB hqD hqc hqr
  have hlt : ∀ t ∈ Ioo 0 r, bst θ r < bst θ t := by
    intro t ht
    have h1 := hgap t ⟨ht.1, ht.2.le⟩
    have h2 := hneg t ht
    have hp : 0 < sin t * sin (θ - t) :=
      mul_pos (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]))
        (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1]))
    by_contra hc
    rw [not_lt] at hc
    have : 0 ≤ sin t * sin (θ - t) * (bst θ r - bst θ t) := mul_nonneg hp.le (by linarith)
    nlinarith
  have hrle := r_le hθ hθπ hr0 hrθ hlt
  refine ⟨hrle, ?_⟩
  have hd0 := C2076.L2074.δstar_pos
  have hstart := start_bound hθ hθπ hh hr0 (by linarith)
  have hret := ret_bound hθ hθπ hh hr0 hrle
  have hcf := closed_form hθπ hr0 hrθ hA hB hqD hqc hGc hqr
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr0 (by linarith)
  -- the value at the return
  have hPr : ((1 - cos θ) + (sin θ + bst θ r * cos θ) * sin r -
      (-cos θ + bst θ r * sin θ) * cos r) * sin r = sin θ * (1 - cos r) := by
    rw [← hcf r ⟨hr0.le, le_rfl⟩]
    have := hA r ⟨hr0.le, le_rfl⟩
    rw [hqr] at this
    linear_combination (-sin θ) * this
  have hPr' : (1 - cos θ) + (sin θ + bst θ r * cos θ) * sin r -
      (-cos θ + bst θ r * sin θ) * cos r < sin θ ^ 2 * (1 - sin θ) := by
    have h1 : sin θ * (1 - cos r) < sin θ * (sin θ * (1 - sin θ) * sin r) :=
      mul_lt_mul_of_pos_left hret hs0
    have h2 : ((1 - cos θ) + (sin θ + bst θ r * cos θ) * sin r -
        (-cos θ + bst θ r * sin θ) * cos r) * sin r < (sin θ ^ 2 * (1 - sin θ)) * sin r := by
      rw [hPr]; linarith
    exact lt_of_mul_lt_mul_right h2 hsr.le
  intro t ht
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hN : sin θ ^ 2 * (1 - sin θ) - (1 - cos θ) < 0 := by
    have : sin θ ^ 2 * (1 - sin θ) ≤ 1 := by nlinarith [sin_sq_add_cos_sq θ]
    linarith
  have hI := interp (A := sin θ + bst θ r * cos θ) (B := -cos θ + bst θ r * sin θ) hr0
    (by linarith) ht hN (by linarith) (by linarith)
  have hG : -(sin θ ^ 2 * G t) < sin θ ^ 2 * (1 - sin θ) := by rw [hcf t ht]; linarith
  have hs2 : 0 < sin θ ^ 2 := by positivity
  nlinarith

end AngledSofa.Obtuse.PatternI.C2087V
