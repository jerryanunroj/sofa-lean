import Mathlib

/-!
# Lemma 19.5.8: one-variable calculus

The elementary facts used in the proof of **Lemma 19.5.8** (comparison of the wall and arm
integrals). Write `B_h(y) = sin(hy)/sin h` and `E_h(y) = e^{−λh(1−y)}`.

* `exp_tangent`: (19.14) `e^{−w} ≥ (2 − w)/(2 + w)` for `w ≥ 0` ("which is `tanh(w/2) ≤ w/2`").
* `xcot_anti`: `x cot x` decreases on `(0, π)`.
* `Bf_mono`: `B_h` increases with `h` ("since `x cot x` decreases").
* `Bpart`: `(B_h − y)/h²` increases with `h` ("it vanishes at both endpoints and its negative
  second derivative in `y` is `B_h`, so it too increases with `h` by concavity of the
  difference").
* `Epart`: `(E_h − y)/h²` decreases with `h` when `λH ≤ 2`.
* `scale_le`: `B_h − E_h ≤ k²(B_H − E_H)` with `k = h/H`.
* `tangent_B`: for `π/2 ≤ H < π`, `B_H − B_{π/2} ≤ (−H cot H)(1 − y)` ("its tangent at `y = 1`
  bounds the gain at the wall").
* `chord_ref`: the positive part of `e^{−P(1−y)} − sin(πy/2)` lies below `(R − y)⁺`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set

/-! ## Generic monotonicity and concavity tools -/

lemma mono_of_hasDeriv {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (h : ∀ x ∈ interior D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact h x hx)

lemma anti_of_hasDeriv {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (h : ∀ x ∈ interior D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact h x hx)

/-- A second derivative `≤ 0` makes the first derivative antitone. -/
lemma anti_deriv2 {f' f'' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (h : ∀ x ∈ Ioo a b, f'' x ≤ 0) : AntitoneOn f' (Icc a b) :=
  anti_of_hasDeriv (convex_Icc a b) hf (by rw [interior_Icc]; exact h)

/-- A concave function (antitone derivative) that is nonnegative at both endpoints is
nonnegative. -/
lemma concave_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn f' (Icc a b)) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ y ∈ Icc a b, 0 ≤ f y := by
  intro y hy
  by_contra hneg
  push Not at hneg
  have hya : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have hyb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
  have hc : ∀ {c d : ℝ}, a ≤ c → d ≤ b → ContinuousOn f (Icc c d) := fun hac hdb x hx =>
    (hf x ⟨hac.trans hx.1, hx.2.trans hdb⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ1, hξ1, e1⟩ := exists_hasDerivAt_eq_slope f f' hya (hc le_rfl hy.2)
    (fun x hx => hf x ⟨hx.1.le, hx.2.le.trans hy.2⟩)
  obtain ⟨ξ2, hξ2, e2⟩ := exists_hasDerivAt_eq_slope f f' hyb (hc hy.1 le_rfl)
    (fun x hx => hf x ⟨hy.1.trans hx.1.le, hx.2.le⟩)
  have h1 : f' ξ1 < 0 := by rw [e1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h2 : 0 < f' ξ2 := by rw [e2]; exact div_pos (by linarith) (by linarith)
  have := hanti ⟨hξ1.1.le, (hξ1.2.trans hyb).le⟩ ⟨(hya.trans hξ2.1).le, hξ2.2.le⟩
    (hξ1.2.trans hξ2.1).le
  linarith

/-- A concave function lies below its tangent at the right endpoint. -/
lemma tangent_le {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn f' (Icc a b)) : ∀ y ∈ Icc a b, f y ≤ f b - f' b * (b - y) := by
  intro y hy
  rcases hy.2.lt_or_eq with hyb | hyb
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' hyb
      (fun x hx => (hf x ⟨hy.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨hy.1.trans hx.1.le, hx.2.le⟩)
    have hb : b ∈ Icc a b := ⟨hy.1.trans hyb.le, le_rfl⟩
    have h1 := hanti ⟨(hy.1.trans hξ.1.le), hξ.2.le⟩ hb hξ.2.le
    have h2 : f b - f y = f' ξ * (b - y) := by rw [e]; field_simp [(sub_pos.2 hyb).ne']
    nlinarith [sub_pos.2 hyb]
  · subst hyb; simp

/-! ## The exponential -/

/-- (19.14): `(2 + w)e^{−w} ≥ 2 − w` for `w ≥ 0`, that is `e^{−w} ≥ (2 − w)/(2 + w)`. -/
lemma exp_tangent {w : ℝ} (hw : 0 ≤ w) : 2 - w ≤ (2 + w) * exp (-w) := by
  have hmono : MonotoneOn (fun w => (2 + w) * exp (-w) - (2 - w)) (Ici 0) := by
    refine mono_of_hasDeriv (convex_Ici 0) (f' := fun w => 1 - (1 + w) * exp (-w))
      (fun x _ => ?_) (fun x _ => ?_)
    · have h1 : HasDerivAt (fun w : ℝ => exp (-w)) (-exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h2 := (((hasDerivAt_id x).const_add 2).mul h1).sub ((hasDerivAt_id x).const_sub 2)
      refine h2.congr_deriv ?_
      simp only [id]; ring
    · have := add_one_le_exp x
      have h3 : (1 + x) * exp (-x) ≤ exp x * exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h3
      show 0 ≤ 1 - (1 + x) * exp (-x)
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hw) hw
  simp only [neg_zero, exp_zero, add_zero, mul_one] at this
  linarith

/-- The quartic Taylor lower bound for `e^x`, `x ≥ 0`. -/
lemma exp_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ exp x := by
  have := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- The chord of `1 − e^{−x}` from `0`: `x (1 − e^{−y}) ≤ y (1 − e^{−x})` for `0 ≤ x ≤ y`
(concavity of `Z` in its length). -/
lemma exp_chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (1 - exp (-y)) ≤ y * (1 - exp (-x)) := by
  rcases hxy.lt_or_eq with hlt | heq
  · have hy : 0 < y := hx.trans_lt hlt
    have hk0 : 0 ≤ x / y := div_nonneg hx hy.le
    have hk1 : x / y ≤ 1 := (div_le_one hy).2 hlt.le
    have hc := convexOn_exp.2 (mem_univ (-y)) (mem_univ 0) hk0 (by linarith : 0 ≤ 1 - x / y)
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
    have e : x / y * -y = -x := by field_simp
    rw [e] at hc
    have : y * exp (-x) ≤ x * exp (-y) + (y - x) := by
      have := mul_le_mul_of_nonneg_left hc hy.le
      have e2 : y * (x / y * exp (-y) + (1 - x / y)) = x * exp (-y) + (y - x) := by
        field_simp
      linarith
    linarith
  · subst heq; exact le_rfl

/-! ## The sine ratio -/

/-- `x cot x` decreases on `(0, π)`. -/
lemma xcot_anti : AntitoneOn (fun x => x * cos x / sin x) (Ioo 0 π) := by
  refine anti_of_hasDeriv (convex_Ioo 0 π) (f' := fun x => (sin x * cos x - x) / sin x ^ 2)
    (fun x hx => ?_) (fun x hx => ?_)
  · have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have h := ((hasDerivAt_id x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) hs
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, id]
    rw [div_left_inj' (pow_ne_zero 2 hs)]
    linear_combination (-x) * sin_sq_add_cos_sq x
  · rw [interior_Ioo] at hx
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h1 := sin_le (by linarith [hx.1] : 0 ≤ 2 * x)
    rw [sin_two_mul] at h1
    linarith

/-- (P1) For `0 < a ≤ b < π`: `b cos b sin a ≤ a cos a sin b`. -/
lemma xcot_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    b * cos b * sin a ≤ a * cos a * sin b := by
  have h := xcot_anti ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  simp only at h
  rw [div_le_div_iff₀ hsb hsa] at h
  linarith

/-- The ratio `B_h(y) = sin(hy)/sin h`. -/
def Bf (h y : ℝ) : ℝ := sin (h * y) / sin h

/-- `B_h(y)` increases with `h` on `(0, π)`. -/
lemma Bf_mono {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {h H : ℝ} (h0 : 0 < h) (hhH : h ≤ H)
    (hH : H < π) : Bf h y ≤ Bf H y := by
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have hm : MonotoneOn (fun g => sin (g * y) / sin g) (Icc h H) := by
      refine mono_of_hasDeriv (convex_Icc h H)
        (f' := fun g => (y * cos (g * y) * sin g - sin (g * y) * cos g) / sin g ^ 2)
        (fun g hg => ?_) (fun g hg => ?_)
      · have hs : sin g ≠ 0 :=
          (sin_pos_of_pos_of_lt_pi (h0.trans_le hg.1) (hg.2.trans_lt hH)).ne'
        have h1 : HasDerivAt (fun g => sin (g * y)) (cos (g * y) * y) g := by
          simpa using ((hasDerivAt_id g).mul_const y).sin
        refine (h1.div (hasDerivAt_sin g) hs).congr_deriv ?_
        ring
      · rw [interior_Icc] at hg
        have hg0 : 0 < g := h0.trans hg.1
        apply div_nonneg _ (sq_nonneg _)
        have hgy : 0 < g * y := mul_pos hg0 hy0
        have hle : g * y ≤ g := by nlinarith [hy.2]
        have := xcot_le hgy hle (hg.2.trans hH)
        have h2 : g * (sin (g * y) * cos g) ≤ g * (y * cos (g * y) * sin g) := by
          nlinarith
        have := le_of_mul_le_mul_left h2 hg0
        linarith
    exact hm ⟨le_rfl, hhH⟩ ⟨hhH, le_rfl⟩ hhH
  · subst hy0; simp [Bf]

lemma Bf_one {h : ℝ} (hs : sin h ≠ 0) : Bf h 1 = 1 := by simp [Bf, hs]

lemma Bf_zero (h : ℝ) : Bf h 0 = 0 := by simp [Bf]

lemma Bf_nonneg {h y : ℝ} (h0 : 0 < h) (hh : h < π) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ Bf h y := by
  unfold Bf
  apply div_nonneg _ (sin_pos_of_pos_of_lt_pi h0 hh).le
  apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h0.le hy.1)
  nlinarith [hy.2]

/-- `y ↦ B_h(y)` and its derivatives. -/
lemma hasDerivAt_Bf (h y : ℝ) : HasDerivAt (Bf h) (h * cos (h * y) / sin h) y := by
  have h1 : HasDerivAt (fun y => sin (h * y)) (cos (h * y) * h) y := by
    simpa using ((hasDerivAt_id y).const_mul h).sin
  refine (h1.div_const (sin h)).congr_deriv ?_
  ring

lemma hasDerivAt_dBf (h y : ℝ) :
    HasDerivAt (fun y => h * cos (h * y) / sin h) (-(h ^ 2) * Bf h y) y := by
  have h1 : HasDerivAt (fun y => cos (h * y)) (-sin (h * y) * h) y := by
    simpa using ((hasDerivAt_id y).const_mul h).cos
  refine ((h1.const_mul h).div_const (sin h)).congr_deriv ?_
  unfold Bf; ring

/-- `(B_h − y)/h²` increases with `h` on `(0, π)`. -/
lemma Bpart {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {h H : ℝ} (h0 : 0 < h) (hhH : h ≤ H)
    (hH : H < π) : (Bf h y - y) / h ^ 2 ≤ (Bf H y - y) / H ^ 2 := by
  have hH0 : 0 < H := h0.trans_le hhH
  have hsh : sin h ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (hhH.trans_lt hH)).ne'
  have hsH : sin H ≠ 0 := (sin_pos_of_pos_of_lt_pi hH0 hH).ne'
  set D : ℝ → ℝ := fun y => (Bf H y - y) / H ^ 2 - (Bf h y - y) / h ^ 2 with hD
  set D' : ℝ → ℝ := fun y => (H * cos (H * y) / sin H - 1) / H ^ 2 -
    (h * cos (h * y) / sin h - 1) / h ^ 2 with hD'
  have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' x) x := fun x _ =>
    ((((hasDerivAt_Bf H x).sub (hasDerivAt_id x)).div_const _).sub
      (((hasDerivAt_Bf h x).sub (hasDerivAt_id x)).div_const _))
  have hd2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt D' (Bf h x - Bf H x) x := by
    intro x _
    refine (((hasDerivAt_dBf H x).sub_const 1).div_const _).sub
      (((hasDerivAt_dBf h x).sub_const 1).div_const _) |>.congr_deriv ?_
    field_simp
    ring
  have hanti := anti_deriv2 hd2 (fun x hx => by
    have := Bf_mono ⟨hx.1.le, hx.2.le⟩ h0 hhH hH
    linarith)
  have := concave_nonneg hd1 hanti (by simp [hD, Bf_zero]) (by simp [hD, Bf_one hsh, Bf_one hsH])
    y hy
  simp only [hD] at this
  linarith

/-- `E_h(y) = e^{−λh(1−y)}`. -/
def Ef (l h y : ℝ) : ℝ := exp (-(l * h * (1 - y)))

/-- `(E_h − y)/h²` decreases with `h` while `λh ≤ 2`. -/
lemma Epart {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {l h H : ℝ} (hl : 0 ≤ l) (h0 : 0 < h)
    (hhH : h ≤ H) (hlH : l * H ≤ 2) : (Ef l H y - y) / H ^ 2 ≤ (Ef l h y - y) / h ^ 2 := by
  have hz : 0 ≤ 1 - y := by linarith [hy.2]
  have ha : AntitoneOn (fun g => (Ef l g y - y) / g ^ 2) (Icc h H) := by
    refine anti_of_hasDeriv (convex_Icc h H)
      (f' := fun g => (-(l * (1 - y)) * Ef l g y * g ^ 2 - (Ef l g y - y) * (2 * g)) /
        (g ^ 2) ^ 2) (fun g hg => ?_) (fun g hg => ?_)
    · have hg0 : g ≠ 0 := (h0.trans_le hg.1).ne'
      have h1 : HasDerivAt (fun g => Ef l g y) (-(l * (1 - y)) * Ef l g y) g := by
        have : HasDerivAt (fun g => -(l * g * (1 - y))) (-(l * (1 - y))) g := by
          have := ((hasDerivAt_id g).const_mul l).mul_const (1 - y)
          simpa using this.fun_neg
        refine this.exp.congr_deriv ?_
        unfold Ef; ring
      have h2 : HasDerivAt (fun g : ℝ => g ^ 2) (2 * g) g := by
        simpa using hasDerivAt_pow 2 g
      exact (h1.sub_const y).div h2 (pow_ne_zero 2 hg0)
    · rw [interior_Icc] at hg
      have hg0 : 0 < g := h0.trans hg.1
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      set w := l * g * (1 - y) with hw
      have hw0 : 0 ≤ w := by positivity
      have hw2 : w ≤ 2 * (1 - y) := by
        have : l * g ≤ 2 := by nlinarith [hg.2]
        rw [hw]; nlinarith
      have hE : Ef l g y = exp (-w) := rfl
      have ht := exp_tangent hw0
      rw [hE]
      have : -(l * (1 - y)) * exp (-w) * g ^ 2 - (exp (-w) - y) * (2 * g) =
          g * (2 * y - (2 + w) * exp (-w)) := by rw [hw]; ring
      rw [this]
      apply mul_nonpos_of_nonneg_of_nonpos hg0.le
      linarith
  exact ha ⟨le_rfl, hhH⟩ ⟨hhH, le_rfl⟩ hhH

/-- The scaling step of Lemma 19.5.8: `B_h − E_h ≤ k²(B_H − E_H)` with `k = h/H`. -/
lemma scale_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {l h H : ℝ} (hl : 0 ≤ l) (h0 : 0 < h)
    (hhH : h ≤ H) (hH : H < π) (hlH : l * H ≤ 2) :
    Bf h y - Ef l h y ≤ (h / H) ^ 2 * (Bf H y - Ef l H y) := by
  have hH0 : 0 < H := h0.trans_le hhH
  have h1 := Bpart hy h0 hhH hH
  have h2 := Epart hy hl h0 hhH hlH
  have e : Bf h y - Ef l h y = h ^ 2 * ((Bf h y - y) / h ^ 2 - (Ef l h y - y) / h ^ 2) := by
    field_simp; ring
  have e2 : (h / H) ^ 2 * (Bf H y - Ef l H y) =
      h ^ 2 * ((Bf H y - y) / H ^ 2 - (Ef l H y - y) / H ^ 2) := by
    field_simp; ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- For `π/2 ≤ H < π`: `B_H(y) − sin(πy/2) ≤ (−H cot H)(1 − y)`. -/
lemma tangent_B {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {H : ℝ} (hH0 : π / 2 ≤ H) (hH : H < π) :
    Bf H y - sin (π / 2 * y) ≤ -(H * cos H / sin H) * (1 - y) := by
  have hHp : 0 < H := lt_of_lt_of_le (by linarith [pi_pos]) hH0
  have hsH : sin H ≠ 0 := (sin_pos_of_pos_of_lt_pi hHp hH).ne'
  have hB0 : ∀ x, Bf (π / 2) x = sin (π / 2 * x) := fun x => by simp [Bf]
  set f : ℝ → ℝ := fun y => Bf H y - Bf (π / 2) y with hf
  set f' : ℝ → ℝ := fun y => H * cos (H * y) / sin H - π / 2 * cos (π / 2 * y) / sin (π / 2)
    with hf'
  have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x _ =>
    (hasDerivAt_Bf H x).sub (hasDerivAt_Bf (π / 2) x)
  have hd2 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt f' (-(H ^ 2) * Bf H x - -((π / 2) ^ 2) * Bf (π / 2) x) x := fun x _ =>
    (hasDerivAt_dBf H x).sub (hasDerivAt_dBf (π / 2) x)
  have hanti := anti_deriv2 hd2 (fun x hx => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have h1 := Bf_mono hx' (by linarith [pi_pos]) hH0 hH
    have h2 := Bf_nonneg (h := H) (by linarith [pi_pos]) hH hx'
    have h3 : (π / 2) ^ 2 ≤ H ^ 2 := by nlinarith [pi_pos]
    nlinarith)
  have := tangent_le hd1 hanti y hy
  simp only [hf, hf', Bf_one hsH, sub_self,
    mul_one, cos_pi_div_two, mul_zero, zero_div, sub_zero, hB0, sin_pi_div_two] at this
  linarith

/-! ## The reference angle -/

/-- The convex difference `g(y) = e^{−P(1−y)} − sin(πy/2)` lies below `(R − y)⁺` on `[0, 1]`
when `e^{−P} ≤ R` and `g(R) ≤ 0`. -/
lemma chord_ref {P R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hP : exp (-P) ≤ R)
    (hgR : exp (-(P * (1 - R))) ≤ sin (π / 2 * R)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    exp (-(P * (1 - y))) - sin (π / 2 * y) ≤ max (R - y) 0 := by
  set g : ℝ → ℝ := fun y => exp (-(P * (1 - y))) - sin (π / 2 * y) with hg
  set g' : ℝ → ℝ := fun y => P * exp (-(P * (1 - y))) - π / 2 * cos (π / 2 * y) with hg'
  have hd1 : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun y => -(P * (1 - y))) P x := by
      simpa using ((hasDerivAt_id x).const_sub 1 |>.const_mul P).fun_neg
    have h2 : HasDerivAt (fun y => sin (π / 2 * y)) (cos (π / 2 * x) * (π / 2)) x := by
      simpa using ((hasDerivAt_id x).const_mul (π / 2)).sin
    refine (h1.exp.sub h2).congr_deriv ?_
    ring
  have hd2 : ∀ x, HasDerivAt g' (P ^ 2 * exp (-(P * (1 - x))) +
      (π / 2) ^ 2 * sin (π / 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y => -(P * (1 - y))) P x := by
      simpa using ((hasDerivAt_id x).const_sub 1 |>.const_mul P).fun_neg
    have h2 : HasDerivAt (fun y => cos (π / 2 * y)) (-sin (π / 2 * x) * (π / 2)) x := by
      simpa using ((hasDerivAt_id x).const_mul (π / 2)).cos
    refine ((h1.exp.const_mul P).sub (h2.const_mul (π / 2))).congr_deriv ?_
    ring
  -- `g'' ≥ 0` on `[0, 1]`
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ P ^ 2 * exp (-(P * (1 - x))) +
      (π / 2) ^ 2 * sin (π / 2 * x) := by
    intro x hx
    have : 0 ≤ sin (π / 2 * x) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
    positivity
  rcases le_total y R with hyR | hyR
  · -- on `[0, R]`, below the chord from `(0, R)` to `(R, 0)`
    have hanti := anti_deriv2 (f' := fun x => -1 - g' x)
      (f'' := fun x => -(P ^ 2 * exp (-(P * (1 - x))) + (π / 2) ^ 2 * sin (π / 2 * x)))
      (a := 0) (b := R) (fun x _ => (hd2 x).const_sub (-1))
      (fun x hx => by
        have := hpos x ⟨hx.1.le, hx.2.le.trans hR1⟩
        linarith)
    have := concave_nonneg (f := fun x => R - x - g x)
      (fun x _ => ((hasDerivAt_id x).const_sub R).sub (hd1 x))
      hanti (by simp [hg]; linarith) (by simp [hg]; linarith) y ⟨hy.1, hyR⟩
    simp only [hg] at this
    have := le_max_left (R - y) 0
    linarith
  · have hanti := anti_deriv2 (f' := fun x => -g' x)
      (f'' := fun x => -(P ^ 2 * exp (-(P * (1 - x))) + (π / 2) ^ 2 * sin (π / 2 * x)))
      (a := R) (b := 1) (fun x _ => (hd2 x).fun_neg)
      (fun x hx => by
        have := hpos x ⟨hR0.le.trans hx.1.le, hx.2.le⟩
        linarith)
    have := concave_nonneg (f := fun x => -g x) (fun x _ => (hd1 x).fun_neg)
      hanti (by simp [hg]; linarith) (by simp [hg]) y ⟨hyR, hy.2⟩
    simp only [hg] at this
    have := le_max_right (R - y) 0
    linarith

end AngledSofa.Obtuse.PatternI.S1957
