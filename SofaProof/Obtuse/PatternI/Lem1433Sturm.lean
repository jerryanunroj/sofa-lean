import SofaProof.Teardrop.Basic

/-!
# Two comparisons for Lemma 14.3.3

The proof of Lemma 14.3.3 (growth of `sT`) uses two inequalities, which we prove here.

* **Comparison of the two differences** (`sturm_comparison`). For `0 ≤ y ≤ γ`,
  `ω(y) = s sin y / (1 - a cos y) ≥ sin(νy/2) / sin X`, where `a = cos γ`, `s = sin γ` and
  `X = νγ/2`. The paper: "the ratio of the first to the second decreases to one by the
  Wronskian comparison of Lemma 14.2.2". Here `-ω''/ω = (1 + a cos y - 2a²)/(1 - a cos y)² ≥ 1/s²
  ≥ (ν/2)²`, so the Wronskian `W = ω' f - ω f'` of `ω` and `f = sin(νy/2)` decreases from
  `W(0) = 0`. Hence `ω / f` decreases, and it equals `1 / sin X` at `y = γ`.
* **`a / r∗ ≤ 2`** (`one_add_a_sin_X_ge`). This is `σ̂ cos X ≤ (1 + a) sin X`. The paper uses
  `a/r∗ = 2n/3 < 2` from (14.8). We prove it from `X ≥ σ̂/(2 cos(γ/2))`, which holds because
  `sin γ ≤ γ cos(γ/2)`, together with Taylor bounds for `sin` and `cos`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set

/-- `ω(y) = s sin y / (1 - a cos y)`. -/
def omg (a s y : ℝ) : ℝ := s * sin y / (1 - a * cos y)

/-- The Wronskian `ω' f - ω f'` with `f = sin(λ y)`. -/
def wron (a s l y : ℝ) : ℝ :=
  s * (cos y - a) / (1 - a * cos y) ^ 2 * sin (l * y) - omg a s y * (l * cos (l * y))

theorem one_sub_a_cos_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (y : ℝ) : 0 < 1 - a * cos y := by
  have := cos_le_one y
  nlinarith

theorem hasDerivAt_omg {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (y : ℝ) :
    HasDerivAt (omg a s) (s * (cos y - a) / (1 - a * cos y) ^ 2) y := by
  have hD := one_sub_a_cos_pos ha0 ha1 y
  have h1 : HasDerivAt (fun y => 1 - a * cos y) (a * sin y) y := by
    simpa using ((hasDerivAt_cos y).const_mul a).const_sub 1
  have h2 := ((hasDerivAt_sin y).const_mul s).fun_div h1 hD.ne'
  refine h2.congr_deriv ?_
  rw [show s * cos y * (1 - a * cos y) - s * sin y * (a * sin y) = s * (cos y - a) by
    linear_combination (-(a * s)) * sin_sq_add_cos_sq y]

theorem hasDerivAt_wron {a s l : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (y : ℝ) :
    HasDerivAt (wron a s l)
      (s * sin y * sin (l * y) / (1 - a * cos y) ^ 3 *
        (l ^ 2 * (1 - a * cos y) ^ 2 - (1 + a * cos y - 2 * a ^ 2))) y := by
  have hD := one_sub_a_cos_pos ha0 ha1 y
  have h1 : HasDerivAt (fun y => 1 - a * cos y) (a * sin y) y := by
    simpa using ((hasDerivAt_cos y).const_mul a).const_sub 1
  have hn : HasDerivAt (fun y => s * (cos y - a)) (s * -sin y) y :=
    ((hasDerivAt_cos y).sub_const a).const_mul s
  have hq := hn.fun_div (h1.fun_pow 2) (pow_ne_zero 2 hD.ne')
  have hf : HasDerivAt (fun y => sin (l * y)) (cos (l * y) * l) y := by
    simpa using ((hasDerivAt_id y).const_mul l).sin
  have hg : HasDerivAt (fun y => l * cos (l * y)) (l * (-sin (l * y) * l)) y := by
    have := ((hasDerivAt_id y).const_mul l).cos
    simpa using this.const_mul l
  have h := (hq.fun_mul hf).fun_sub ((hasDerivAt_omg (s := s) ha0 ha1 y).fun_mul hg)
  unfold wron
  refine h.congr_deriv ?_
  unfold omg
  have hD' := hD.ne'
  field_simp
  push_cast
  ring

/-- **Comparison of the two differences** (proof of Lemma 14.3.3). -/
theorem sturm_comparison {γ l : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ π / 2) (hl : 0 < l)
    (hl2 : l ^ 2 * sin γ ^ 2 ≤ 1) (hX : l * γ ≤ π / 2) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ γ) :
    sin (l * y) * (1 - cos γ * cos y) ≤ sin γ * sin y * sin (l * γ) := by
  set a := cos γ with ha
  set s := sin γ with hs
  have hpi := pi_pos
  have ha0 : 0 ≤ a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hγ2
  have hs0 : 0 < s := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hsa : s ^ 2 + a ^ 2 = 1 := sin_sq_add_cos_sq γ
  have ha1 : a < 1 := by nlinarith
  -- the Wronskian is nonpositive on `[0, γ]`
  have hW' : ∀ x ∈ Icc 0 γ, s * sin x * sin (l * x) / (1 - a * cos x) ^ 3 *
      (l ^ 2 * (1 - a * cos x) ^ 2 - (1 + a * cos x - 2 * a ^ 2)) ≤ 0 := by
    intro x hx
    have hD := one_sub_a_cos_pos ha0 ha1 x
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have hlx : 0 ≤ sin (l * x) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.1])
      (by nlinarith [hx.2])
    have hcx : a ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
    have hc1 := cos_le_one x
    set w := a * cos x
    have hw1 : a ^ 2 ≤ w := by nlinarith
    have hw2 : w ≤ a := by nlinarith
    have hE : (1 - w) ^ 2 ≤ s ^ 2 * (1 + w - 2 * a ^ 2) := by
      have : s ^ 2 = 1 - a ^ 2 := by linarith
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.2 hw1) (by nlinarith : (0 : ℝ) ≤ 3 - 2 * a ^ 2 - w)]
    have hK : l ^ 2 * (1 - w) ^ 2 ≤ 1 + w - 2 * a ^ 2 := by
      have h1 : l ^ 2 * (1 - w) ^ 2 * s ^ 2 ≤ (1 - w) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hl2 (sq_nonneg (1 - w))
        linarith
      have h2 : 0 < s ^ 2 := by positivity
      nlinarith
    apply mul_nonpos_of_nonneg_of_nonpos _ (by linarith)
    positivity
  have hWanti : AntitoneOn (wron a s l) (Icc 0 γ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 γ)
      (fun x _ => (hasDerivAt_wron ha0 ha1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_wron ha0 ha1 x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_wron ha0 ha1 x).deriv]
    exact hW' x ⟨hx.1.le, hx.2.le⟩
  have hW0 : wron a s l 0 = 0 := by simp [wron, omg]
  have hWle : ∀ x ∈ Icc 0 γ, wron a s l x ≤ 0 := fun x hx =>
    hW0 ▸ hWanti ⟨le_rfl, hγ.le⟩ hx hx.1
  rcases hy0.lt_or_eq with hy | hy
  swap
  · subst hy; simp
  -- the ratio `ω / f` decreases on `[y, γ]`
  have hf : ∀ x ∈ Icc y γ, 0 < sin (l * x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1]) (by nlinarith [hx.2])
  have hderiv : ∀ x ∈ Icc y γ, HasDerivAt (fun x => omg a s x / sin (l * x))
      (wron a s l x / sin (l * x) ^ 2) x := by
    intro x hx
    have hfx : HasDerivAt (fun y => sin (l * y)) (cos (l * x) * l) x := by
      simpa using ((hasDerivAt_id x).const_mul l).sin
    have := (hasDerivAt_omg (s := s) ha0 ha1 x).div hfx (hf x hx).ne'
    refine this.congr_deriv ?_
    unfold wron
    ring
  have hanti : AntitoneOn (fun x => omg a s x / sin (l * x)) (Icc y γ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y γ)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hWle x ⟨by linarith [hx.1], hx.2.le⟩) (sq_nonneg _)
  have h := hanti ⟨le_rfl, hy1⟩ ⟨hy1, le_rfl⟩ hy1
  simp only at h
  have hωγ : omg a s γ = 1 := by
    unfold omg
    rw [← hs, ← ha, div_eq_one_iff_eq (by nlinarith)]
    nlinarith
  rw [hωγ] at h
  have hfy := hf y ⟨le_rfl, hy1⟩
  have hfγ := hf γ ⟨hy1, le_rfl⟩
  have hD := one_sub_a_cos_pos ha0 ha1 y
  unfold omg at h
  rw [div_div, le_div_iff₀ (by positivity), one_div, inv_mul_eq_div, div_le_iff₀ hfγ] at h
  linarith

/-- The polynomial core of `one_sub_cos_sin_X_ge`, with `z = L²` and `k = cos(γ/2)`. -/
theorem poly_core {k z : ℝ} (hk1 : k ≤ 1) (hk0 : 1 / 2 ≤ k ^ 2) (hkp : 0 < k)
    (hz : 4 * k ^ 2 * z = 4 - (1 - 2 * k ^ 2) ^ 2) :
    1 - (z / 2) * (1 - z / 24) ^ 2 ≤ k * (1 - z / 6) := by
  have hk7 : 7 / 10 ≤ k := by nlinarith
  have hz1 : z ≤ 2 := by nlinarith
  have hk2 : k ^ 2 ≤ 1 := by nlinarith
  have hz0 : 3 / 4 ≤ z := by
    nlinarith [mul_nonneg (sub_nonneg.2 hk2) (by positivity : (0 : ℝ) ≤ 3 + 4 * k ^ 2)]
  nlinarith [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hz0),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hk7)]

open Teardrop in
/-- **`a / r∗ ≤ 2`** in the proof of Lemma 14.3.3, in the form `σ̂ cos X ≤ (1 + a) sin X`. -/
theorem one_sub_cos_sin_X_ge {θ : ℝ} (h : Angle θ) :
    sigmaHat θ * cos (X θ) ≤ (1 - cos θ) * sin (X θ) := by
  have hpi := pi_pos
  set γ := π - θ with hγ
  have hγ0 : 0 < γ := h.gamma_pos
  have hγ2 : γ ≤ π / 2 := h.gamma_le
  set k := cos (γ / 2) with hk
  have hkp : 0 < k := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hk1 : k ≤ 1 := cos_le_one _
  have hk2 : k ^ 2 = 1 / 2 + cos γ / 2 := by
    rw [hk, cos_sq (γ / 2), show 2 * (γ / 2) = γ by ring]
  have hcγ : cos γ = -cos θ := h.cos_gamma
  have hcγ0 : 0 ≤ cos γ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hγ2
  have hs : sin θ = 2 * sin (γ / 2) * k := by
    have e : sin θ = sin γ := by rw [hγ]; exact h.sin_gamma.symm
    rw [e, hk, ← sin_two_mul]; ring_nf
  have hsγ : sin θ ≤ γ * k := by
    have := sin_le (show 0 ≤ γ / 2 by linarith)
    rw [hs]; nlinarith
  have hσ := h.sigmaHat_pos
  have hσ2 := h.sigmaHat_sq
  have hsθ := h.sin_pos
  set L := sigmaHat θ / (2 * k) with hL
  have hL0 : 0 < L := by positivity
  have hLX : L ≤ X θ := by
    unfold X
    rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← hγ]
    nlinarith
  have hX := h.X_le_pi_div_two
  have hcos : cos (X θ) ≤ cos L := cos_le_cos_of_nonneg_of_le_pi hL0.le (by linarith) hLX
  have hsin : sin L ≤ sin (X θ) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hX hLX
  -- Taylor bounds
  set hh := L / 2 - (L / 2) ^ 3 / 6 with hhh
  have hh0 : 0 ≤ hh := by
    have : L / 2 ≤ 1 := by linarith [pi_le_four]
    have : (L / 2) ^ 2 ≤ 1 := by nlinarith
    rw [hhh]; nlinarith
  have hsh : hh ≤ sin (L / 2) := sin_ge_sub_cube (by linarith)
  have hcosL : cos L ≤ 1 - 2 * hh ^ 2 := by
    have e : cos L = 1 - 2 * sin (L / 2) ^ 2 := by
      rw [show L = 2 * (L / 2) by ring, cos_two_mul, show 2 * (L / 2) / 2 = L / 2 by ring]
      linarith [sin_sq_add_cos_sq (L / 2)]
    rw [e]; nlinarith
  have hsinL : L - L ^ 3 / 6 ≤ sin L := sin_ge_sub_cube hL0.le
  have hcore := poly_core (z := L ^ 2) hk1 (by linarith) hkp (by
    rw [hL, div_pow]; field_simp; rw [hσ2]; nlinarith)
  have hσL : sigmaHat θ = 2 * k * L := by rw [hL]; field_simp
  have h1c : 1 - cos θ = 2 * k ^ 2 := by linarith
  have hkey : sigmaHat θ * (1 - 2 * hh ^ 2) ≤ (1 - cos θ) * (L - L ^ 3 / 6) := by
    rw [hσL, h1c, hhh]
    have e1 : 2 * (L / 2 - (L / 2) ^ 3 / 6) ^ 2 = (L ^ 2 / 2) * (1 - L ^ 2 / 24) ^ 2 := by ring
    rw [e1]
    have e2 : 2 * k ^ 2 * (L - L ^ 3 / 6) = 2 * k * L * (k * (1 - L ^ 2 / 6)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hcore (by positivity)
  have h1c0 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  calc sigmaHat θ * cos (X θ) ≤ sigmaHat θ * (1 - 2 * hh ^ 2) :=
        mul_le_mul_of_nonneg_left (hcos.trans hcosL) hσ.le
    _ ≤ (1 - cos θ) * (L - L ^ 3 / 6) := hkey
    _ ≤ (1 - cos θ) * sin (X θ) := mul_le_mul_of_nonneg_left (hsinL.trans hsin) h1c0

end AngledSofa.Obtuse.PatternI
