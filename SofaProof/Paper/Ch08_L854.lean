import SofaProof.Acute.Uniq2RegOne
import SofaProof.OnePhase.Connected

/-!
# Lemma 8.5.4 (The core stays inside the cap)

For `θ ∈ (0, π/2)` the one-phase corner path `q = (q₁, q₂)` (`OnePhase.Q1`, `OnePhase.Q2`, in
the translated coordinates of `SofaProof/OnePhase/`) lies in the cap `K_θ` (`OnePhase.cap θ`),
strictly in its interior for `0 < t < θ`. Its maximum height satisfies
`max_t q₂(t) = 1 − (1 + c − e^{(θ/2) cot θ})/(c cos(θ/2)) ≤ π/4`.

* `lemma854_mem_cap`: `q(t) ∈ K_θ` for `t ∈ [0, θ]` (`OnePhase.inCap_Q`, `Walls.lean`);
* `lemma854_mem_interior`: `q(t) ∈ int K_θ` for `t ∈ (0, θ)` (from the strict inequalities
  `OnePhase.Q2_pos`, `OnePhase.Q2_lt_one`, `OnePhase.aval_Q_neg`, `OnePhase.bval_Q_neg` and
  `OnePhase.mem_interior_cap`, `Acute/Uniq2RegOne.lean`);
* `lemma854_max`: `q₂(θ/2) = 1 − (1 + c − e^{(θ/2) cot θ})/(c cos(θ/2))` is the maximum of `q₂`
  on `[0, θ]`;
* `lemma854_le_pi_div_four`: this maximum is `≤ π/4`. As in the printed proof,
  `1 − q₂(θ/2) ≥ 1 − Z_*` with `Z_* = (e^{kb} − 1)/c`, `b = θ/2`, and the chord bound for the
  exponential, `e^x − 1 ≤ x/(1 − x/2)` (`lemma854_exp_chord`), gives `Z_* ≤ 2θ/(4s − cθ)`.
  The printed proof bounds the denominator `2M(c) − c/2 = (4s − cθ)/(2θ)` below by `4/π` by
  concavity in `c`; we use instead that `4 sin θ − θ cos θ − 8θ/π` is concave in `θ` on
  `[0, π/2]` (its second derivative is `θ cos θ − 2 sin θ < 0`) and vanishes at both ends
  (`lemma854_denom`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa
open AngledSofa.OnePhase

variable {θ : ℝ}

/-- **Lemma 8.5.4** (containment): the corner path lies in `K_θ`. -/
theorem lemma854_mem_cap (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    pt (Q1 θ t) (Q2 θ t) ∈ cap θ := by
  show InCap θ ((pt (Q1 θ t) (Q2 θ t)) 0) ((pt (Q1 θ t) (Q2 θ t)) 1)
  simp only [pt_zero, pt_one]
  exact inCap_Q h0 h1 ht

/-- **Lemma 8.5.4** (strict containment): for `0 < t < θ` the corner path lies in the interior
of `K_θ`. -/
theorem lemma854_mem_interior (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    pt (Q1 θ t) (Q2 θ t) ∈ interior (cap θ) :=
  mem_interior_cap (Q2_pos h0 h1 ht) (Q2_lt_one h0 h1 (Ioo_subset_Icc_self ht))
    fun _ ht' => ⟨aval_Q_neg h0 h1 (Ioo_subset_Icc_self ht) ht',
      bval_Q_neg h0 h1 (Ioo_subset_Icc_self ht) ht'⟩

/-- The value of the corner height at the middle of the turn:
`q₂(θ/2) = 1 − (1 + c − e^{(θ/2) cot θ})/(c cos(θ/2))`. -/
theorem lemma854_Q2_half (h0 : 0 < θ) (h1 : θ < π / 2) :
    Q2 θ (θ / 2) =
      1 - (1 + cos θ - exp ((θ / 2) * (cos θ / sin θ))) / (cos θ * cos (θ / 2)) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hh0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := sin_eq_half θ
  have hA : (F θ (θ / 2) - cos θ / sin θ) * sin θ =
      (exp (cos θ / sin θ * (θ / 2)) - 1) / cos θ := by
    rw [F]
    field_simp
    linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ
  have hsub : θ - θ / 2 = θ / 2 := by ring
  have key : cos (θ / 2) + tan (θ / 2) * sin (θ / 2) = 1 / cos (θ / 2) := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination sin_sq_add_cos_sq (θ / 2)
  have e2 : 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) =
      (exp (cos θ / sin θ * (θ / 2)) - 1) / (cos θ * cos (θ / 2)) := by
    rw [div_mul_eq_div_div, ← hA, hsθ]
    field_simp
  rw [Q2, Y2, OnePhase.G, hsub, key, mul_comm (θ / 2) (cos θ / sin θ)]
  have e3 : 1 + (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) +
      (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) - 1 / cos (θ / 2) =
      1 + 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) - 1 / cos (θ / 2) := by ring
  rw [e3, e2]
  field_simp
  ring

/-- **Lemma 8.5.4** (the maximum height): `q₂` attains its maximum on `[0, θ]` at `θ/2`, with
value `1 − (1 + c − e^{(θ/2) cot θ})/(c cos(θ/2))`. -/
theorem lemma854_max (h0 : 0 < θ) (h1 : θ < π / 2) :
    IsGreatest (Q2 θ '' Icc 0 θ)
      (1 - (1 + cos θ - exp ((θ / 2) * (cos θ / sin θ))) / (cos θ * cos (θ / 2))) := by
  rw [← lemma854_Q2_half h0 h1]
  refine ⟨⟨θ / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact Q2_le_half h0 h1 ht

/-- The chord (Padé) bound for the exponential: `e^x (1 − x/2) ≤ 1 + x/2` for `x ≥ 0`. -/
theorem lemma854_exp_chord {x : ℝ} (hx : 0 ≤ x) : exp x * (1 - x / 2) ≤ 1 + x / 2 := by
  set h : ℝ → ℝ := fun x => 1 + x / 2 - exp x * (1 - x / 2) with hh
  have hd : ∀ y, HasDerivAt h (1 / 2 - exp y * (1 - y) / 2) y := fun y => by
    have := (((hasDerivAt_id y).div_const 2).const_add 1).sub
      ((hasDerivAt_exp y).mul (((hasDerivAt_id y).div_const 2).const_sub 1))
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    have h1 : 1 - y ≤ exp (-y) := by linarith [add_one_le_exp (-y)]
    have h2 : exp y * (1 - y) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (exp_pos y).le
      rwa [← exp_add, add_neg_cancel, exp_zero] at this
    linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [hh, exp_zero] at this
  linarith

/-- The denominator bound: `8θ/π ≤ 4 sin θ − θ cos θ` on `[0, π/2]`, with equality at both
ends. The left side minus the right side is concave in `θ`. -/
theorem lemma854_denom (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : 8 * θ / π ≤ 4 * sin θ - θ * cos θ := by
  have hpi := pi_pos
  set g : ℝ → ℝ := fun x => 4 * sin x - x * cos x - 8 * x / π with hg
  set g' : ℝ → ℝ := fun x => 3 * cos x + x * sin x - 8 / π with hg'
  set g'' : ℝ → ℝ := fun x => x * cos x - 2 * sin x with hg''
  have hd : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have := (((hasDerivAt_sin x).const_mul 4).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).sub
      (((hasDerivAt_id x).const_mul 8).div_const π)
    refine this.congr_deriv ?_
    simp only [hg', id]; ring
  have hd' : ∀ x, HasDerivAt g' (g'' x) x := fun x => by
    have := (((hasDerivAt_cos x).const_mul 3).add ((hasDerivAt_id x).mul (hasDerivAt_sin x))).sub_const
      (8 / π)
    refine this.congr_deriv ?_
    simp only [hg'', id]; ring
  have hconc : ConcaveOn ℝ (Icc 0 (π / 2)) g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => (hd' x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
    have htan : x < tan x := lt_tan hx.1 hx.2
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    simp only [hg'']
    linarith
  have hmin := hconc.ge_on_segment (x := 0) (y := π / 2) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩ (z := θ) (by rw [segment_eq_Icc (by linarith)]; exact ⟨h0, h1⟩)
  have e0 : g 0 = 0 := by simp [hg]
  have e1 : g (π / 2) = 0 := by
    simp only [hg, sin_pi_div_two, cos_pi_div_two]
    field_simp
    ring
  rw [e0, e1, min_self] at hmin
  simp only [hg] at hmin
  linarith

/-- **Lemma 8.5.4** (the bound): the maximum height of the corner path is at most `π/4`. -/
theorem lemma854_le_pi_div_four (h0 : 0 < θ) (h1 : θ < π / 2) :
    1 - (1 + cos θ - exp ((θ / 2) * (cos θ / sin θ))) / (cos θ * cos (θ / 2)) ≤ π / 4 := by
  have hpi := pi_pos
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hh0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hh1 : cos (θ / 2) ≤ 1 := cos_le_one _
  set x := (θ / 2) * (cos θ / sin θ) with hx
  set E := exp x with hE
  -- `θ c ≤ s`, so `0 ≤ x ≤ 1/2`
  have htan : θ < tan θ := lt_tan h0 h1
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x * (2 * sin θ) = θ * cos θ := by rw [hx]; field_simp
  have hxle : x ≤ 1 / 2 := by nlinarith
  -- `Z_* = (E − 1)/c ≤ 1` (`exp_half_le`)
  have hEle : E ≤ 1 + cos θ := by
    have := exp_half_le h0 h1
    rwa [mul_comm (cos θ / sin θ) (θ / 2)] at this
  -- the chord bound: `(E − 1)(1 − x/2) ≤ x`
  have hch := lemma854_exp_chord hx0
  have hch' : (E - 1) * (1 - x / 2) ≤ x := by nlinarith
  -- the denominator bound
  have hden := lemma854_denom h0.le h1.le
  rw [div_le_iff₀ hpi] at hden
  -- `E − 1 ≤ (π/4) c`
  have hZ : E - 1 ≤ π / 4 * cos θ := by
    have hpos : 0 < 1 - x / 2 := by linarith
    -- `x ≤ (π/4) c (1 − x/2)`, i.e. `8θ ≤ π(4s − cθ)` after multiplying by `16 s / c`
    have key : x ≤ π / 4 * cos θ * (1 - x / 2) := by
      have : 16 * sin θ * x ≤ 16 * sin θ * (π / 4 * cos θ * (1 - x / 2)) := by
        have e : 16 * sin θ * (π / 4 * cos θ * (1 - x / 2)) =
            cos θ * (π * (4 * sin θ - θ * cos θ)) := by
          linear_combination (-(π * cos θ)) * hx1
        rw [e]
        have e' : 16 * sin θ * x = 8 * (θ * cos θ) := by linear_combination 8 * hx1
        rw [e']
        nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    by_contra hcon
    rw [not_le] at hcon
    have := mul_lt_mul_of_pos_right hcon hpos
    linarith
  -- `q₂(θ/2) ≤ Z_* ≤ π/4`
  have hnum : 0 ≤ 1 + cos θ - E := by linarith
  have h2 : (1 + cos θ - E) / cos θ ≤ (1 + cos θ - E) / (cos θ * cos (θ / 2)) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    nlinarith
  have h3 : 1 - (1 + cos θ - E) / cos θ = (E - 1) / cos θ := by field_simp; ring
  have h4 : (E - 1) / cos θ ≤ π / 4 := by rw [div_le_iff₀ hc]; linarith
  linarith

/-- **Lemma 8.5.4 (The core stays inside the cap)**, as printed: for `θ ∈ (0, π/2)` the path
lies in `K_θ`, strictly in its interior for `0 < t < θ`, and its maximum height is
`max_t q₂(t) = 1 − (1 + c − e^{(θ/2) cot θ})/(c cos(θ/2)) ≤ π/4`. -/
theorem lemma854 (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∀ t ∈ Icc 0 θ, pt (Q1 θ t) (Q2 θ t) ∈ cap θ) ∧
    (∀ t ∈ Ioo 0 θ, pt (Q1 θ t) (Q2 θ t) ∈ interior (cap θ)) ∧
    IsGreatest (Q2 θ '' Icc 0 θ)
      (1 - (1 + cos θ - exp ((θ / 2) * (cos θ / sin θ))) / (cos θ * cos (θ / 2))) ∧
    1 - (1 + cos θ - exp ((θ / 2) * (cos θ / sin θ))) / (cos θ * cos (θ / 2)) ≤ π / 4 :=
  ⟨fun _ ht => lemma854_mem_cap h0 h1 ht, fun _ ht => lemma854_mem_interior h0 h1 ht,
    lemma854_max h0 h1, lemma854_le_pi_div_four h0 h1⟩

end AngledSofa.Paper
