import SofaProof.FivePhase.HalfMoment

/-!
# The endpoint gap (Section A.3)

The analytic lemma behind "the sign at the boundary" of Section A.3: the comparisons of the
kernels of the linearized matching equations with their quadratic profiles,
`K_L(L y) ≥ L y (1 - y)` (`kernelK_lower`) and `1 - W_L(L y) ≥ y²` (`weightW_bounds`), and the
lemma "Endpoint gap from the two moments" (`endpoint_gap`).

For the final numerical inequality we use the Taylor bound `sin L ≤ L - L³/6 + L⁵/100` and a
Bernstein certificate on `[0, 0.7854]` (with `π < 3.1416`), instead of the paper's
monotonicity argument and the travel-time bound `ℓ∘`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-- The kernel `K_L(y) = sin y - (1 - cos y) cot (L / 2)`, written with
`cot (L / 2) = sin L / (1 - cos L)`. -/
def kernelK (L y : ℝ) : ℝ := sin y - (1 - cos y) * (sin L / (1 - cos L))

/-- `t cos t ≤ sin t` on `[0, π / 2)`. -/
theorem mul_cos_le_sin {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 2) : t * cos t ≤ sin t := by
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩
  have := le_tan h₀ h₁
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
  exact this

/-- **The minorant of the kernel** (the comparison `K_L(L y) ≥ L y (1 - y)`):
`y (L - y) / L ≤ K_L(y)` on `[0, L]` for `0 < L ≤ π / 2`. -/
theorem kernelK_lower {L y : ℝ} (hL₀ : 0 < L) (hL : L ≤ π / 2) (hy₀ : 0 ≤ y) (hy : y ≤ L) :
    y * (L - y) / L ≤ kernelK L y := by
  set a := y / 2 with ha
  set b := (L - y) / 2 with hb
  have hya : y = 2 * a := by rw [ha]; ring
  have hLab : L = 2 * a + 2 * b := by rw [ha, hb]; ring
  have ha₀ : 0 ≤ a := by rw [ha]; linarith
  have hb₀ : 0 ≤ b := by rw [hb]; linarith
  have hab : 0 < a + b := by rw [ha, hb]; linarith
  have hapi : a < π / 2 := by linarith [pi_pos]
  have hbpi : b < π / 2 := by linarith [pi_pos]
  have hsa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha₀ (by linarith)
  have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb₀ (by linarith)
  have hS : 0 < sin (a + b) := sin_pos_of_pos_of_lt_pi hab (by linarith [pi_pos])
  have hka := mul_cos_le_sin ha₀ hapi
  have hkb := mul_cos_le_sin hb₀ hbpi
  -- the core inequality `a b sin (a + b) ≤ (a + b) sin a sin b`
  have key : a * b * sin (a + b) ≤ (a + b) * sin a * sin b := by
    rw [sin_add]
    have h1 := mul_le_mul_of_nonneg_left hkb (mul_nonneg ha₀ hsa)
    have h2 := mul_le_mul_of_nonneg_left hka (mul_nonneg hb₀ hsb)
    nlinarith
  have hcL : 1 - cos L = 2 * sin (a + b) ^ 2 := by
    rw [hLab, show 2 * a + 2 * b = 2 * (a + b) by ring, cos_two_mul, cos_sq']; ring
  have hnum : sin y + sin (L - y) - sin L = 4 * sin a * sin b * sin (a + b) := by
    rw [hya, show L - 2 * a = 2 * b by rw [hLab]; ring, hLab,
      show 2 * a + 2 * b = 2 * (a + b) by ring, sin_two_mul, sin_two_mul, sin_two_mul,
      sin_add, cos_add]
    linear_combination (-2 * sin a * cos a) * sin_sq_add_cos_sq b +
      (-2 * sin b * cos b) * sin_sq_add_cos_sq a
  have hc0 : 0 < 1 - cos L := by rw [hcL]; positivity
  have hK : kernelK L y = (sin y + sin (L - y) - sin L) / (1 - cos L) := by
    rw [kernelK, sin_sub L y]
    field_simp
    ring
  rw [hK, hnum, hcL, div_le_div_iff₀ hL₀ (by positivity)]
  rw [hya, hLab]
  have : 0 ≤ sin (a + b) := hS.le
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 16 * sin (a + b))]

/-- The weight `1 - W_L(y) = (1 - cos y) / (1 - cos L)` lies in `[y² / L², 1]` on `[0, L]`. -/
theorem weightW_bounds {L y : ℝ} (hL₀ : 0 < L) (hL : L ≤ π) (hy₀ : 0 ≤ y) (hy : y ≤ L) :
    y ^ 2 / L ^ 2 ≤ (1 - cos y) / (1 - cos L) ∧ (1 - cos y) / (1 - cos L) ≤ 1 := by
  have hc : 0 < 1 - cos L := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hL hL₀
    rw [cos_zero] at this; linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hc]
    have := sq_mul_one_sub_cos_le hy₀ hy hL
    linarith
  · rw [div_le_one hc]
    have := cos_le_cos_of_nonneg_of_le_pi hy₀ hL hy
    linarith

/-- The numerical inequality at the end of the lemma "Endpoint gap from the two moments":
`2 sin² L < L (7/6 + w(L)/6 + L/8)` with `w(L) = L² (1 + L/2) / 12`, for `0 < L ≤ π / 4`. -/
theorem endpoint_numeric {L : ℝ} (hL₀ : 0 < L) (hL : L ≤ π / 4) :
    2 * sin L ^ 2 < L * (7 / 6 + L ^ 2 * (1 + L / 2) / 12 / 6 + L / 8) := by
  have hb : L ≤ 3927 / 5000 := by linarith [pi_lt_d4]
  have hL1 : |L| ≤ 1 := by rw [abs_of_pos hL₀]; linarith
  have hsb := sin_bound hL1
  rw [abs_of_pos hL₀] at hsb
  have hup : sin L ≤ L - L ^ 3 / 6 + L ^ 5 / 100 := by
    have := (abs_le.mp hsb).2; linarith
  have hs0 : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL₀.le (by linarith [pi_pos])
  have hsq : sin L ^ 2 ≤ (L - L ^ 3 / 6 + L ^ 5 / 100) ^ 2 := pow_le_pow_left₀ hs0 hup 2
  set t := 3927 / 5000 - L with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hL' : L = 3927 / 5000 - t := by rw [ht]; ring
  have hbern : 7 / 6 + L ^ 2 * (1 + L / 2) / 12 / 6 + L / 8 -
      2 * L * (1 - L ^ 2 / 6 + L ^ 4 / 100) ^ 2 - 1 / 1000 =
      (6830078125000000000000000000000000/666299314031399858599156819944261:ℝ) * (L ^ 0 * t ^ 9) + (5871337890625000000000000000000000/74033257114599984288795202216029:ℝ) * (L ^ 1 * t ^ 8) + (58967905087890625000000000000000000/222099771343799952866385606648087:ℝ) * (L ^ 2 * t ^ 7) + (15923220024977539062500000000000000/31728538763399993266626515235441:ℝ) * (L ^ 3 * t ^ 6) + (229225253224609375000000000000000/391710355103703620575635990561:ℝ) * (L ^ 4 * t ^ 5) + (13659816778598823004662500000000000/31728538763399993266626515235441:ℝ) * (L ^ 5 * t ^ 4) + (687053770839928279850000000000000/3525393195933332585180723915049:ℝ) * (L ^ 6 * t ^ 3) + (3668967678127709133091087383500000/74033257114599984288795202216029:ℝ) * (L ^ 7 * t ^ 2) + (1203700722841541537446524301000000/222099771343799952866385606648087:ℝ) * (L ^ 8 * t ^ 1) + (17788636313497453927833100680055739/3331496570156999292995784099721305000:ℝ) * (L ^ 9 * t ^ 0) := by
    rw [hL']; ring
  have hpos : 0 ≤ (6830078125000000000000000000000000/666299314031399858599156819944261:ℝ) * (L ^ 0 * t ^ 9) + (5871337890625000000000000000000000/74033257114599984288795202216029:ℝ) * (L ^ 1 * t ^ 8) + (58967905087890625000000000000000000/222099771343799952866385606648087:ℝ) * (L ^ 2 * t ^ 7) + (15923220024977539062500000000000000/31728538763399993266626515235441:ℝ) * (L ^ 3 * t ^ 6) + (229225253224609375000000000000000/391710355103703620575635990561:ℝ) * (L ^ 4 * t ^ 5) + (13659816778598823004662500000000000/31728538763399993266626515235441:ℝ) * (L ^ 5 * t ^ 4) + (687053770839928279850000000000000/3525393195933332585180723915049:ℝ) * (L ^ 6 * t ^ 3) + (3668967678127709133091087383500000/74033257114599984288795202216029:ℝ) * (L ^ 7 * t ^ 2) + (1203700722841541537446524301000000/222099771343799952866385606648087:ℝ) * (L ^ 8 * t ^ 1) + (17788636313497453927833100680055739/3331496570156999292995784099721305000:ℝ) * (L ^ 9 * t ^ 0) := by positivity
  have h1 : 2 * (L - L ^ 3 / 6 + L ^ 5 / 100) ^ 2 =
      L * (2 * L * (1 - L ^ 2 / 6 + L ^ 4 / 100) ^ 2) := by ring
  have h2 : 2 * L * (1 - L ^ 2 / 6 + L ^ 4 / 100) ^ 2 + 1 / 1000 ≤
      7 / 6 + L ^ 2 * (1 + L / 2) / 12 / 6 + L / 8 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hL₀.le
  nlinarith

/-- Integral of a cubic polynomial over `[0, L]`. -/
theorem integral_cubic (a0 a1 a2 a3 L : ℝ) :
    ∫ y in (0 : ℝ)..L, (a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3) =
      a0 * L + a1 * L ^ 2 / 2 + a2 * L ^ 3 / 3 + a3 * L ^ 4 / 4 := by
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt
      (fun y => a0 * y + a1 * y ^ 2 / 2 + a2 * y ^ 3 / 3 + a3 * y ^ 4 / 4)
      (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) x := fun x _ => by
    have := ((((hasDerivAt_id' x).const_mul a0).add
      (((hasDerivAt_pow 2 x).const_mul a1).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul a2).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul a3).div_const 4)
    exact this.congr_deriv (by push_cast; ring)
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- **Lemma "Endpoint gap from the two moments"** (Section A.3), for `L ≤ π / 4`:
if `z ≥ min {1, (1 + u + x) / 2}` on `[0, L]` and the two moments satisfy
`∫ K_L z ≤ u + ξ` and `∫ (1 - W_L) z + ξ ≤ 1 - V` with `u, ξ ≥ 0`, then
`V < cos (2 L) + 2 L - L`.  (The paper states `V < cos θ + θ - L` for `θ ≥ 2 L`; we need
only `θ = 2 L`.) -/
theorem endpoint_gap {L u ξ V : ℝ} {z : ℝ → ℝ} (hL₀ : 0 < L) (hL : L ≤ π / 4) (hu : 0 ≤ u)
    (hξ : 0 ≤ ξ) (hz : IntervalIntegrable z volume 0 L)
    (hzb : ∀ y ∈ Icc 0 L, min 1 ((1 + u + y) / 2) ≤ z y)
    (hK : ∫ y in (0 : ℝ)..L, kernelK L y * z y ≤ u + ξ)
    (hW : (∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * z y) + ξ ≤ 1 - V) :
    V < cos (2 * L) + L := by
  have hL1 : L ≤ 3927 / 5000 := by linarith [pi_lt_d4]
  have hLπ : L ≤ π := by linarith [pi_pos]
  have hLπ2 : L ≤ π / 2 := by linarith [pi_pos]
  set w := L ^ 2 / 12 + L ^ 3 / 24 with hw
  have hz1 : ∀ y ∈ Icc 0 L, (1 + y) / 2 ≤ z y := fun y hy =>
    le_trans (le_min (by linarith [hy.2]) (by linarith)) (hzb y hy)
  -- the first moment bounds `u + ξ` from below by `w(L)`
  have hKc : ContinuousOn (kernelK L) (uIcc 0 L) := by
    unfold kernelK; exact Continuous.continuousOn (by fun_prop)
  have h1 : ∫ y in (0 : ℝ)..L, y * (L - y) / L * ((1 + y) / 2) ≤
      ∫ y in (0 : ℝ)..L, kernelK L y * z y := by
    refine intervalIntegral.integral_mono_on hL₀.le
      (by apply Continuous.intervalIntegrable; fun_prop) (hz.continuousOn_mul hKc)
      fun y hy => ?_
    have hk := kernelK_lower hL₀ hLπ2 hy.1 hy.2
    have h0 : 0 ≤ y * (L - y) / L := div_nonneg (mul_nonneg hy.1 (by linarith [hy.2])) hL₀.le
    exact mul_le_mul hk (hz1 y hy) (by linarith [hy.1]) (le_trans h0 hk)
  have e1 : ∫ y in (0 : ℝ)..L, y * (L - y) / L * ((1 + y) / 2) = w := by
    rw [intervalIntegral.integral_congr (g := fun y => 0 + 1 / 2 * y +
      (1 / 2 - 1 / (2 * L)) * y ^ 2 + (-(1 / (2 * L))) * y ^ 3) fun y _ => by
        simp only; field_simp; ring]
    rw [integral_cubic, hw]; field_simp; ring
  have hwu : w ≤ u + ξ := by linarith
  have hwL : w + L ≤ 1 := by
    rw [hw]; nlinarith [mul_nonneg hL₀.le hL₀.le, mul_nonneg (mul_nonneg hL₀.le hL₀.le) hL₀.le]
  -- the second moment
  have hWc : ContinuousOn (fun y => (1 - cos y) / (1 - cos L)) (uIcc 0 L) :=
    Continuous.continuousOn (by fun_prop)
  have h2 : ∫ y in (0 : ℝ)..L, y ^ 2 / L ^ 2 * ((1 + w + y) / 2) ≤
      ∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * (z y + ξ / 2) := by
    refine intervalIntegral.integral_mono_on hL₀.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      ((hz.add intervalIntegrable_const).continuousOn_mul hWc) fun y hy => ?_
    obtain ⟨hW1, -⟩ := weightW_bounds hL₀ hLπ hy.1 hy.2
    have hzy : (1 + w + y) / 2 ≤ z y + ξ / 2 := by
      have := hzb y hy
      have : (1 + w + y) / 2 - ξ / 2 ≤ min 1 ((1 + u + y) / 2) :=
        le_min (by linarith [hy.2]) (by linarith)
      linarith
    exact mul_le_mul hW1 hzy (by have : 0 ≤ w := by positivity
                                 linarith [hy.1]) (le_trans (by positivity) hW1)
  have e2 : ∫ y in (0 : ℝ)..L, y ^ 2 / L ^ 2 * ((1 + w + y) / 2) =
      (1 + w) * L / 6 + L ^ 2 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun y => 0 + 0 * y +
      ((1 + w) / (2 * L ^ 2)) * y ^ 2 + (1 / (2 * L ^ 2)) * y ^ 3) fun y _ => by
        simp only; field_simp; ring]
    rw [integral_cubic]; field_simp; ring
  have e3 : ∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * (z y + ξ / 2) =
      (∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * z y) +
        ∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * (ξ / 2) := by
    rw [← intervalIntegral.integral_add (hz.continuousOn_mul hWc)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext y; ring
  have h3 : ∫ y in (0 : ℝ)..L, (1 - cos y) / (1 - cos L) * (ξ / 2) ≤ L * (ξ / 2) := by
    have := intervalIntegral.integral_mono_on (μ := volume) hL₀.le
      (f := fun y => (1 - cos y) / (1 - cos L) * (ξ / 2)) (g := fun _ => ξ / 2)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const
      fun y hy => by
        obtain ⟨-, hW2⟩ := weightW_bounds hL₀ hLπ hy.1 hy.2
        have := mul_le_mul_of_nonneg_right hW2 (by linarith : 0 ≤ ξ / 2)
        linarith
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    linarith
  have hV : (1 + w) * L / 6 + L ^ 2 / 8 ≤ 1 - V := by
    nlinarith
  have hnum := endpoint_numeric hL₀ hL
  have hcos : cos (2 * L) = 1 - 2 * sin L ^ 2 := by
    rw [cos_two_mul, cos_sq']; ring
  rw [hcos]
  have : L * (7 / 6 + L ^ 2 * (1 + L / 2) / 12 / 6 + L / 8) =
      L + ((1 + w) * L / 6 + L ^ 2 / 8) := by rw [hw]; ring
  linarith

end AngledSofa.FivePhase
