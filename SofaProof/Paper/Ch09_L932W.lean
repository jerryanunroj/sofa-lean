import SofaProof.Paper.Ch09_L932

/-!
# Lemma 9.3.2: continuity of `I_{a,b}` in the `W^{1,2}` norm

Lemma 9.3.2 calls
`I_{a,b}(h; P, Q) = ½ ∫_a^b (h² − h'²) dψ + ½ [h(ψ) Z_ψ · v_ψ]_a^b` (9.1)
"a continuous quadratic form in `h ∈ W^{1,2}(a, b)` and `P`, `Q`". `Ch09_L932.lean` proves the
formula, the quadratic dependence along affine lines (`lemma932_quadratic`) and the variation
formulas. This file proves the continuity.

Mathlib has no Sobolev spaces. We work with Lipschitz `h` (as in `Ch09_L932.lean`, Lipschitz
functions on `ℝ`; their restrictions to `[a, b]` are exactly the Lipschitz functions on `[a, b]`,
a dense subspace of `W^{1,2}(a, b)`), with the `W^{1,2}` norm
`‖h‖ = (∫_a^b (h² + h'²))^{1/2}` (`lemma932Wn`). We prove:

* `lemma932W_cauchySchwarz`: `|∫_a^b f g| ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}`;
* `lemma932W_sq_le`, `lemma932W_abs_le`: the one-dimensional trace bound
  `sup_{[a,b]} |h| ≤ S ‖h‖` with `S = (1 + 1/(b − a))^{1/2}`;
* `lemma932W_continuity`: the local Lipschitz bound
  `|I(h; P, Q) − I(g; P', Q')| ≤ (2 + S) (‖h − g‖ + ‖P − P'‖ + ‖Q − Q'‖) (‖h‖ + ‖g‖ + ‖P‖ + ‖Q‖)`;
* `lemma932W_continuous`: `I_{a,b}` is continuous at every `(h, P, Q)` for the norm
  `‖h − g‖ + ‖P − P'‖ + ‖Q − Q'‖` (the ε–δ form).

So `I_{a,b}` extends uniquely to a continuous function on the completion, `W^{1,2}(a, b) × ℝ² × ℝ²`.
That extension itself is not constructed here.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Interval Topology

/-- The `W^{1,2}(a, b)` norm `‖h‖ = (∫_a^b (h² + h'²))^{1/2}`. -/
def lemma932Wn (a b : ℝ) (h : ℝ → ℝ) : ℝ := √(∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2))

/-! ## Integrability of Lipschitz data -/

theorem lemma932W_ii_sq {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) (a b : ℝ) :
    IntervalIntegrable (fun ψ => h ψ ^ 2) volume a b :=
  (hh.continuous.pow 2).intervalIntegrable a b

theorem lemma932W_ii_dsq {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) (a b : ℝ) :
    IntervalIntegrable (fun ψ => deriv h ψ ^ 2) volume a b :=
  (lemma932_ii_deriv_mul hh hh a b).congr fun t _ => (sq (deriv h t)).symm

theorem lemma932W_ii_deriv {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) (a b : ℝ) :
    IntervalIntegrable (deriv h) volume a b :=
  lemma932_intervalIntegrable_of_bound (measurable_deriv h) L (fun t => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hh
    rwa [Real.norm_eq_abs] at this) a b

theorem lemma932W_ii_E {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) (a b : ℝ) :
    IntervalIntegrable (fun ψ => h ψ ^ 2 + deriv h ψ ^ 2) volume a b :=
  (lemma932W_ii_sq hh a b).add (lemma932W_ii_dsq hh a b)

theorem lemma932W_E_nonneg {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2) :=
  intervalIntegral.integral_nonneg hab fun _ _ => by positivity

theorem lemma932W_sq_Wn {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    lemma932Wn a b h ^ 2 = ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2) :=
  sq_sqrt (lemma932W_E_nonneg hab)

theorem lemma932W_Wn_nonneg (a b : ℝ) (h : ℝ → ℝ) : 0 ≤ lemma932Wn a b h := sqrt_nonneg _

theorem lemma932W_int_sq_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) {a b : ℝ}
    (hab : a ≤ b) : ∫ ψ in a..b, h ψ ^ 2 ≤ lemma932Wn a b h ^ 2 := by
  rw [lemma932W_sq_Wn hab]
  exact intervalIntegral.integral_mono_on hab (lemma932W_ii_sq hh a b) (lemma932W_ii_E hh a b)
    fun t _ => by nlinarith [sq_nonneg (deriv h t)]

theorem lemma932W_int_dsq_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) {a b : ℝ}
    (hab : a ≤ b) : ∫ ψ in a..b, deriv h ψ ^ 2 ≤ lemma932Wn a b h ^ 2 := by
  rw [lemma932W_sq_Wn hab]
  exact intervalIntegral.integral_mono_on hab (lemma932W_ii_dsq hh a b) (lemma932W_ii_E hh a b)
    fun t _ => by nlinarith [sq_nonneg (h t)]

/-! ## The Cauchy–Schwarz inequality on an interval -/

/-- **Cauchy–Schwarz**: `|∫_a^b f g| ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}`. -/
theorem lemma932W_cauchySchwarz {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (hg : IntervalIntegrable (fun t => g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    |∫ t in a..b, f t * g t| ≤ √(∫ t in a..b, f t ^ 2) * √(∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, g t ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  set α := √A
  set β := √B
  have hα : 0 ≤ α := sqrt_nonneg _
  have hβ : 0 ≤ β := sqrt_nonneg _
  have hαA : α ^ 2 = A := sq_sqrt hA
  have hβB : β ^ 2 = B := sq_sqrt hB
  -- `2 |f g| ≤ s f² + g² / s` for every `s > 0`
  have key : ∀ s : ℝ, 0 < s → |∫ t in a..b, f t * g t| ≤ (s * A + B / s) / 2 := by
    intro s hs
    calc |∫ t in a..b, f t * g t| ≤ ∫ t in a..b, |f t * g t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, (s * f t ^ 2 + g t ^ 2 / s) / 2 := by
          refine intervalIntegral.integral_mono_on hab hfg.abs
            (((hf.const_mul s).add (hg.div_const s)).div_const 2) fun t _ => ?_
          rw [abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h1 : 0 ≤ (s * |f t| - |g t|) ^ 2 := sq_nonneg _
          have h2 : |f t| ^ 2 = f t ^ 2 := sq_abs _
          have h3 : |g t| ^ 2 = g t ^ 2 := sq_abs _
          have : g t ^ 2 / s = g t ^ 2 * s⁻¹ := div_eq_mul_inv _ _
          rw [this]
          have key2 : s⁻¹ * (s * |f t| - |g t|) ^ 2 =
              s * f t ^ 2 - 2 * (|f t| * |g t|) + g t ^ 2 * s⁻¹ := by
            rw [← h2, ← h3]; field_simp; ring
          nlinarith [mul_nonneg (inv_pos.mpr hs).le h1]
      _ = (s * A + B / s) / 2 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf.const_mul s)
            (hg.div_const s), intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min 1 (ε / (α + β + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (α + β + 1) ≤ ε := by
    have := min_le_right 1 (ε / (α + β + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  have hs : 0 < (β + δ) / (α + δ) := div_pos (by linarith) (by linarith)
  have h := key _ hs
  have e1 : (β + δ) / (α + δ) * A ≤ (β + δ) * (α + δ) := by
    rw [← hαA, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (add_nonneg hβ hδ.le) (mul_nonneg hδ.le (by linarith : 0 ≤ 2 * α + δ))]
  have e2 : B / ((β + δ) / (α + δ)) ≤ (β + δ) * (α + δ) := by
    rw [← hβB, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (add_nonneg hα hδ.le) (mul_nonneg hδ.le (by linarith : 0 ≤ 2 * β + δ))]
  nlinarith

/-! ## The trace bound `sup |h| ≤ S ‖h‖` -/

theorem lemma932W_ae_deriv_sq {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) :
    ∀ᵐ t, deriv (fun t => h t * h t) t = 2 * h t * deriv h t := by
  filter_upwards [hh.ae_differentiableAt] with t ht
  have hd : HasDerivAt (fun t => h t * h t) (deriv h t * h t + h t * deriv h t) t :=
    ht.hasDerivAt.mul ht.hasDerivAt
  rw [hd.deriv]; ring

/-- `h(x)² − h(y)² ≤ ∫_a^b (h² + h'²)` for `x, y ∈ [a, b]`. -/
theorem lemma932W_sq_sub_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    h x ^ 2 - h y ^ 2 ≤ ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2) := by
  have hac : AbsolutelyContinuousOnInterval (fun t => h t * h t) y x :=
    ((hh.lipschitzOnWith (s := uIcc y x)).absolutelyContinuousOnInterval).fun_mul
      ((hh.lipschitzOnWith (s := uIcc y x)).absolutelyContinuousOnInterval)
  have hftc := hac.integral_deriv_eq_sub
  have hcongr : ∫ t in y..x, deriv (fun t => h t * h t) t = ∫ t in y..x, 2 * h t * deriv h t :=
    intervalIntegral.integral_congr_ae ((lemma932W_ae_deriv_sq hh).mono fun t ht _ => ht)
  rw [hcongr] at hftc
  have e : h x ^ 2 - h y ^ 2 = ∫ t in y..x, 2 * h t * deriv h t := by rw [hftc]; ring
  rw [e]
  have hE := lemma932W_ii_E hh
  have hF : ∀ c d, IntervalIntegrable (fun t => 2 * h t * deriv h t) volume c d := fun c d =>
    (lemma932W_ii_deriv hh c d).continuousOn_mul ((continuous_const.mul hh.continuous).continuousOn)
  have hpt : ∀ t, |2 * h t * deriv h t| ≤ h t ^ 2 + deriv h t ^ 2 := fun t => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (h t + deriv h t),
      sq_nonneg (h t - deriv h t)]
  have hnn : ∀ c d, 0 ≤ᵐ[volume.restrict (Ioc c d)] fun ψ => h ψ ^ 2 + deriv h ψ ^ 2 :=
    fun c d => ae_of_all _ fun t => by positivity
  rcases le_total y x with hyx | hxy
  · calc ∫ t in y..x, 2 * h t * deriv h t ≤ ∫ t in y..x, (h t ^ 2 + deriv h t ^ 2) :=
          intervalIntegral.integral_mono_on hyx (hF y x) (hE y x) fun t _ => (le_abs_self _).trans
            (hpt t)
      _ ≤ ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2) :=
          intervalIntegral.integral_mono_interval hy.1 hyx hx.2 (hnn a b) (hE a b)
  · rw [intervalIntegral.integral_symm]
    calc -∫ t in x..y, 2 * h t * deriv h t = ∫ t in x..y, -(2 * h t * deriv h t) :=
          (intervalIntegral.integral_neg).symm
      _ ≤ ∫ t in x..y, (h t ^ 2 + deriv h t ^ 2) :=
          intervalIntegral.integral_mono_on hxy (hF x y).neg (hE x y) fun t _ =>
            (neg_le_abs _).trans (hpt t)
      _ ≤ ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2) :=
          intervalIntegral.integral_mono_interval hx.1 hxy hy.2 (hnn a b) (hE a b)

/-- **The trace bound** (squared form): `h(x)² ≤ (1 + 1/(b − a)) ‖h‖²` for `x ∈ [a, b]`. -/
theorem lemma932W_sq_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) :
    h x ^ 2 ≤ (1 + 1 / (b - a)) * lemma932Wn a b h ^ 2 := by
  have hT := lemma932W_int_sq_le hh hab.le
  rw [lemma932W_sq_Wn hab.le] at hT ⊢
  set T := ∫ ψ in a..b, (h ψ ^ 2 + deriv h ψ ^ 2)
  have hpt : ∀ y ∈ Icc a b, h x ^ 2 - T ≤ h y ^ 2 := fun y hy => by
    have := lemma932W_sq_sub_le hh hx hy
    linarith
  have hint : ∫ _ in a..b, (h x ^ 2 - T) ≤ ∫ y in a..b, h y ^ 2 :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (lemma932W_ii_sq hh a b)
      hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hba : 0 < b - a := by linarith
  have k1 : (b - a) * (h x ^ 2 - T) ≤ T := hint.trans hT
  have k2 : h x ^ 2 - T ≤ T / (b - a) := by rw [le_div_iff₀ hba]; linarith
  have k3 : (1 + 1 / (b - a)) * T = T + T / (b - a) := by ring
  linarith

/-- **The trace bound** `|h(x)| ≤ S ‖h‖`, `S = (1 + 1/(b − a))^{1/2}`, for `x ∈ [a, b]`. -/
theorem lemma932W_abs_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) :
    |h x| ≤ √(1 + 1 / (b - a)) * lemma932Wn a b h := by
  have hba : 0 < b - a := by linarith
  rw [← sqrt_sq_eq_abs, ← sqrt_sq (lemma932W_Wn_nonneg a b h),
    ← sqrt_mul (by positivity)]
  exact sqrt_le_sqrt (lemma932W_sq_le hh hab hx)

/-! ## Continuity of `I_{a,b}` -/

theorem lemma932W_ae_deriv_sub {h g : ℝ → ℝ} {Lh Lg : NNReal} (hh : LipschitzWith Lh h)
    (hg : LipschitzWith Lg g) :
    ∀ᵐ t, deriv (fun ψ => h ψ - g ψ) t = deriv h t - deriv g t := by
  filter_upwards [hh.ae_differentiableAt, hg.ae_differentiableAt] with t h1 h2
  have hd : HasDerivAt (fun ψ => h ψ - g ψ) (deriv h t - deriv g t) t :=
    h1.hasDerivAt.sub h2.hasDerivAt
  exact hd.deriv

/-- `(∫ (h + g)²)^{1/2} ≤ 2 (‖h‖ + ‖g‖)` and the same for the derivatives. -/
theorem lemma932W_sqrt_sum_le {h g : ℝ → ℝ} {Lh Lg : NNReal} (hh : LipschitzWith Lh h)
    (hg : LipschitzWith Lg g) {a b : ℝ} (hab : a ≤ b) :
    √(∫ t in a..b, (h t + g t) ^ 2) ≤ 2 * (lemma932Wn a b h + lemma932Wn a b g) ∧
      √(∫ t in a..b, (deriv h t + deriv g t) ^ 2) ≤
        2 * (lemma932Wn a b h + lemma932Wn a b g) := by
  have nh := lemma932W_Wn_nonneg a b h
  have ng := lemma932W_Wn_nonneg a b g
  have hsq : ∀ X : ℝ, X ≤ 2 * lemma932Wn a b h ^ 2 + 2 * lemma932Wn a b g ^ 2 →
      √X ≤ 2 * (lemma932Wn a b h + lemma932Wn a b g) := fun X hX => by
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * (lemma932Wn a b h + lemma932Wn a b g))]
    exact sqrt_le_sqrt (by nlinarith)
  constructor
  · refine hsq _ ?_
    have := lemma932W_int_sq_le hh hab
    have := lemma932W_int_sq_le hg hab
    calc ∫ t in a..b, (h t + g t) ^ 2 ≤ ∫ t in a..b, (2 * h t ^ 2 + 2 * g t ^ 2) :=
          intervalIntegral.integral_mono_on hab (((hh.add hg).continuous.pow 2).intervalIntegrable
            a b) (((lemma932W_ii_sq hh a b).const_mul 2).add ((lemma932W_ii_sq hg a b).const_mul 2))
            fun t _ => by nlinarith [sq_nonneg (h t - g t)]
      _ = 2 * (∫ t in a..b, h t ^ 2) + 2 * ∫ t in a..b, g t ^ 2 := by
          rw [intervalIntegral.integral_add ((lemma932W_ii_sq hh a b).const_mul 2)
            ((lemma932W_ii_sq hg a b).const_mul 2), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ _ := by linarith
  · refine hsq _ ?_
    have := lemma932W_int_dsq_le hh hab
    have := lemma932W_int_dsq_le hg hab
    have hi : IntervalIntegrable (fun t => (deriv h t + deriv g t) ^ 2) volume a b :=
      (((lemma932_ii_deriv_mul hh hh a b).add ((lemma932_ii_deriv_mul hh hg a b).const_mul 2)).add
        (lemma932_ii_deriv_mul hg hg a b)).congr fun t _ => by ring
    calc ∫ t in a..b, (deriv h t + deriv g t) ^ 2 ≤
          ∫ t in a..b, (2 * deriv h t ^ 2 + 2 * deriv g t ^ 2) :=
          intervalIntegral.integral_mono_on hab hi
            (((lemma932W_ii_dsq hh a b).const_mul 2).add ((lemma932W_ii_dsq hg a b).const_mul 2))
            fun t _ => by nlinarith [sq_nonneg (deriv h t - deriv g t)]
      _ = 2 * (∫ t in a..b, deriv h t ^ 2) + 2 * ∫ t in a..b, deriv g t ^ 2 := by
          rw [intervalIntegral.integral_add ((lemma932W_ii_dsq hh a b).const_mul 2)
            ((lemma932W_ii_dsq hg a b).const_mul 2), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ _ := by linarith

/-- **Lemma 9.3.2, continuity** (local Lipschitz bound). For Lipschitz `h`, `g`, `a < b` and
`P, Q, P', Q' ∈ ℝ²`, with `S = (1 + 1/(b − a))^{1/2}` and the `W^{1,2}(a, b)` norm `‖·‖`,
`|I(h; P, Q) − I(g; P', Q')| ≤ (2 + S)(‖h − g‖ + |P − P'| + |Q − Q'|)(‖h‖ + ‖g‖ + |P| + |Q|)`. -/
theorem lemma932W_continuity {h g : ℝ → ℝ} {Lh Lg : NNReal} (hh : LipschitzWith Lh h)
    (hg : LipschitzWith Lg g) {a b : ℝ} (hab : a < b) (P Q P' Q' : ℝ²) :
    |lemma932I a b h P Q - lemma932I a b g P' Q'| ≤
      (2 + √(1 + 1 / (b - a))) *
        (lemma932Wn a b (fun ψ => h ψ - g ψ) + ‖P - P'‖ + ‖Q - Q'‖) *
        (lemma932Wn a b h + lemma932Wn a b g + ‖P‖ + ‖Q‖) := by
  set D : ℝ → ℝ := fun ψ => h ψ - g ψ with hDdef
  have hD : LipschitzWith (Lh + Lg) D := hh.sub hg
  set S := √(1 + 1 / (b - a))
  set nh := lemma932Wn a b h
  set ng := lemma932Wn a b g
  set nd := lemma932Wn a b D
  have hS : 0 ≤ S := sqrt_nonneg _
  have hnh : 0 ≤ nh := lemma932W_Wn_nonneg a b h
  have hng : 0 ≤ ng := lemma932W_Wn_nonneg a b g
  have hnd : 0 ≤ nd := lemma932W_Wn_nonneg a b D
  -- the integral part
  have i1 : IntervalIntegrable (fun ψ => h ψ ^ 2 - deriv h ψ ^ 2) volume a b :=
    (lemma932W_ii_sq hh a b).sub (lemma932W_ii_dsq hh a b)
  have i2 : IntervalIntegrable (fun ψ => g ψ ^ 2 - deriv g ψ ^ 2) volume a b :=
    (lemma932W_ii_sq hg a b).sub (lemma932W_ii_dsq hg a b)
  have i3 : IntervalIntegrable (fun ψ => D ψ * (h ψ + g ψ)) volume a b :=
    (hD.continuous.mul (hh.continuous.add hg.continuous)).intervalIntegrable a b
  have i4 : IntervalIntegrable (fun ψ => deriv D ψ * (deriv h ψ + deriv g ψ)) volume a b :=
    ((lemma932_ii_deriv_mul hD hh a b).add (lemma932_ii_deriv_mul hD hg a b)).congr
      fun t _ => by ring
  have eInt : (∫ ψ in a..b, (h ψ ^ 2 - deriv h ψ ^ 2)) - ∫ ψ in a..b, (g ψ ^ 2 - deriv g ψ ^ 2) =
      (∫ ψ in a..b, D ψ * (h ψ + g ψ)) - ∫ ψ in a..b, deriv D ψ * (deriv h ψ + deriv g ψ) := by
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub i3 i4]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [lemma932W_ae_deriv_sub hh hg] with t ht _
    rw [ht, hDdef]; ring
  -- Cauchy–Schwarz for both integrals
  have hsum := lemma932W_sqrt_sum_le hh hg hab.le
  have hDsq : √(∫ t in a..b, D t ^ 2) ≤ nd := by
    rw [← sqrt_sq hnd]; exact sqrt_le_sqrt (lemma932W_int_sq_le hD hab.le)
  have hDdsq : √(∫ t in a..b, deriv D t ^ 2) ≤ nd := by
    rw [← sqrt_sq hnd]; exact sqrt_le_sqrt (lemma932W_int_dsq_le hD hab.le)
  have cs1 : |∫ t in a..b, D t * (h t + g t)| ≤ nd * (2 * (nh + ng)) := by
    refine (lemma932W_cauchySchwarz hab.le (lemma932W_ii_sq hD a b)
      (((hh.add hg).continuous.pow 2).intervalIntegrable a b) i3).trans ?_
    exact mul_le_mul hDsq hsum.1 (sqrt_nonneg _) hnd
  have cs2 : |∫ t in a..b, deriv D t * (deriv h t + deriv g t)| ≤ nd * (2 * (nh + ng)) := by
    have hi : IntervalIntegrable (fun t => (deriv h t + deriv g t) ^ 2) volume a b :=
      (((lemma932_ii_deriv_mul hh hh a b).add ((lemma932_ii_deriv_mul hh hg a b).const_mul 2)).add
        (lemma932_ii_deriv_mul hg hg a b)).congr fun t _ => by ring
    refine (lemma932W_cauchySchwarz hab.le (lemma932W_ii_dsq hD a b) hi i4).trans ?_
    exact mul_le_mul hDdsq hsum.2 (sqrt_nonneg _) hnd
  -- the boundary terms
  have hbmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hamem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hv : ∀ (R : ℝ²) (t : ℝ), |⟪R, v t⟫| ≤ ‖R‖ := fun R t => by
    have := abs_real_inner_le_norm R (v t)
    rwa [norm_v, mul_one] at this
  have tb : |D b * ⟪Q, v b⟫ + g b * ⟪Q - Q', v b⟫| ≤ S * nd * ‖Q‖ + S * ng * ‖Q - Q'‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (lemma932W_abs_le hD hab hbmem) (hv Q b) (abs_nonneg _)
      (by positivity)) (mul_le_mul (lemma932W_abs_le hg hab hbmem) (hv _ b) (abs_nonneg _)
      (by positivity))
  have ta : |D a * ⟪P, v a⟫ + g a * ⟪P - P', v a⟫| ≤ S * nd * ‖P‖ + S * ng * ‖P - P'‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (lemma932W_abs_le hD hab hamem) (hv P a) (abs_nonneg _)
      (by positivity)) (mul_le_mul (lemma932W_abs_le hg hab hamem) (hv _ a) (abs_nonneg _)
      (by positivity))
  have eI : lemma932I a b h P Q - lemma932I a b g P' Q' =
      (1 / 2) * ((∫ t in a..b, D t * (h t + g t)) -
        ∫ t in a..b, deriv D t * (deriv h t + deriv g t)) +
      (1 / 2) * ((D b * ⟪Q, v b⟫ + g b * ⟪Q - Q', v b⟫) -
        (D a * ⟪P, v a⟫ + g a * ⟪P - P', v a⟫)) := by
    rw [← eInt]
    simp only [lemma932I, hDdef, inner_sub_left]
    ring
  rw [eI]
  set A1 := ∫ t in a..b, D t * (h t + g t)
  set A2 := ∫ t in a..b, deriv D t * (deriv h t + deriv g t)
  set B1 := D b * ⟪Q, v b⟫ + g b * ⟪Q - Q', v b⟫
  set B2 := D a * ⟪P, v a⟫ + g a * ⟪P - P', v a⟫
  set X := nd + ‖P - P'‖ + ‖Q - Q'‖
  set M := nh + ng + ‖P‖ + ‖Q‖
  have hX : nd ≤ X := by have := norm_nonneg (P - P'); have := norm_nonneg (Q - Q'); linarith
  have hM : nh + ng ≤ M := by have := norm_nonneg P; have := norm_nonneg Q; linarith
  have hXM0 : 0 ≤ X := hnd.trans hX
  have k1 : nd * (nh + ng) ≤ X * M := mul_le_mul hX hM (by positivity) hXM0
  have k2 : nd * (‖P‖ + ‖Q‖) ≤ X * M :=
    mul_le_mul hX (by linarith) (by positivity) hXM0
  have k3 : ng * (‖P - P'‖ + ‖Q - Q'‖) ≤ X * M := by
    rw [mul_comm]
    exact mul_le_mul (by linarith [hnd]) (by linarith [norm_nonneg P, norm_nonneg Q, hnh])
      hng hXM0
  have hbound : |(1 / 2) * (A1 - A2) + (1 / 2) * (B1 - B2)| ≤
      (1 / 2) * (|A1| + |A2| + |B1| + |B2|) := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg A1, le_abs_self A1, neg_abs_le A1, le_abs_self A2,
      neg_abs_le A2, le_abs_self B1, neg_abs_le B1, le_abs_self B2, neg_abs_le B2]
  refine hbound.trans ?_
  have hS2 : S * (nd * (‖P‖ + ‖Q‖) + ng * (‖P - P'‖ + ‖Q - Q'‖)) ≤ S * (2 * (X * M)) :=
    mul_le_mul_of_nonneg_left (by linarith) hS
  nlinarith

/-- **Lemma 9.3.2, continuity** (ε–δ form): `I_{a,b}` is continuous at every `(h, P, Q)` for the
`W^{1,2}(a, b)` norm of `h − g` and the norms of `P − P'`, `Q − Q'`. -/
theorem lemma932W_continuous {h : ℝ → ℝ} {Lh : NNReal} (hh : LipschitzWith Lh h) {a b : ℝ}
    (hab : a < b) (P Q : ℝ²) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : ℝ → ℝ) (Lg : NNReal), LipschitzWith Lg g → ∀ P' Q' : ℝ²,
      lemma932Wn a b (fun ψ => h ψ - g ψ) + ‖P - P'‖ + ‖Q - Q'‖ < δ →
        |lemma932I a b h P Q - lemma932I a b g P' Q'| < ε := by
  intro ε hε
  set S := √(1 + 1 / (b - a))
  have hS : 0 ≤ S := sqrt_nonneg _
  set nh := lemma932Wn a b h
  have hnh : 0 ≤ nh := lemma932W_Wn_nonneg a b h
  set M0 := nh + 2 * (nh + 1) + ‖P‖ + ‖Q‖
  have hM0 : 0 < M0 := by have := norm_nonneg P; have := norm_nonneg Q; linarith
  refine ⟨min 1 (ε / ((2 + S) * M0)), lt_min one_pos (div_pos hε (by positivity)), ?_⟩
  intro g Lg hg P' Q' hX
  have hX1 := hX.trans_le (min_le_left _ _)
  have hX2 := hX.trans_le (min_le_right _ _)
  set nd := lemma932Wn a b (fun ψ => h ψ - g ψ)
  have hnd : 0 ≤ nd := lemma932W_Wn_nonneg a b _
  have hng : lemma932Wn a b g ≤ 2 * (nh + nd) := by
    have hD : LipschitzWith (Lh + Lg) (fun ψ => h ψ - g ψ) := hh.sub hg
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * (nh + nd))]
    refine sqrt_le_sqrt ?_
    have e1 := lemma932W_sq_Wn (h := h) hab.le
    have e2 := lemma932W_sq_Wn (h := fun ψ => h ψ - g ψ) hab.le
    have : ∫ ψ in a..b, (g ψ ^ 2 + deriv g ψ ^ 2) ≤ 2 * nh ^ 2 + 2 * nd ^ 2 := by
      rw [e1, e2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((lemma932W_ii_E hh a b).const_mul 2)
          ((lemma932W_ii_E hD a b).const_mul 2)]
      refine intervalIntegral.integral_mono_ae_restrict hab.le (lemma932W_ii_E hg a b)
        (((lemma932W_ii_E hh a b).const_mul 2).add ((lemma932W_ii_E hD a b).const_mul 2)) ?_
      filter_upwards [ae_restrict_of_ae (lemma932W_ae_deriv_sub hh hg)] with t ht
      rw [ht]
      nlinarith [sq_nonneg (h t + (h t - g t)), sq_nonneg (deriv h t + (deriv h t - deriv g t)),
        sq_nonneg (h t - 2 * (h t - g t)), sq_nonneg (deriv h t - 2 * (deriv h t - deriv g t))]
    nlinarith
  have hbd := lemma932W_continuity hh hg hab P Q P' Q'
  set X := nd + ‖P - P'‖ + ‖Q - Q'‖
  have hX0 : 0 ≤ X := by have := norm_nonneg (P - P'); have := norm_nonneg (Q - Q'); linarith
  have hM : nh + lemma932Wn a b g + ‖P‖ + ‖Q‖ ≤ M0 := by
    have : nd ≤ 1 := by have := norm_nonneg (P - P'); have := norm_nonneg (Q - Q'); linarith
    simp only [M0]; nlinarith
  have hpos : 0 < (2 + S) * M0 := by positivity
  calc |lemma932I a b h P Q - lemma932I a b g P' Q'|
      ≤ (2 + S) * X * (nh + lemma932Wn a b g + ‖P‖ + ‖Q‖) := hbd
    _ ≤ (2 + S) * X * M0 := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = X * ((2 + S) * M0) := by ring
    _ < ε / ((2 + S) * M0) * ((2 + S) * M0) := mul_lt_mul_of_pos_right hX2 hpos
    _ = ε := div_mul_cancel₀ _ hpos.ne'

end AngledSofa.Paper
