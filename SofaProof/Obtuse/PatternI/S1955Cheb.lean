import SofaProof.FiveSofa.GapMain

/-!
# The Chebyshev comparison (16.18) of Section 16.3.1

Section 16.3.1 ("The phase at half the excess angle") compares the first two moments of the
reflected arm. With `z = −Y'`, the moment equations give `v − 1 = ∫ W_L z` and `𝗽 = s u = ∫ K_L z`
(`MomentSetup.bridge_WL`, `MomentSetup.bridge_KL`). Since `z` is nondecreasing ("`H` is
nondecreasing, since at a match `X(d) = V < 1` and the jump is upward") and `K_L/W_L` increases,
Chebyshev's integral inequality with weight `W_L` gives (16.18):
`𝗽/(v − 1) ≥ ∫K_L/∫W_L ≥ (L²/6)/(2L/3) = L/4 ≥ 3(v − 1)/8`.

We prove Chebyshev's inequality in the form "subtract the value of `z` at the sign change of
`K_L ∫W_L − W_L ∫K_L`" (`cheb_core`). The sign pattern follows from the product forms
`K_L = 2 sin(x/2) sin((L − x)/2)/sin(L/2)` and `W_L = sin((L + x)/2) sin((L − x)/2)/sin²(L/2)`
(`sign_pattern1618`). The weighted deficit `Zs` of `MomentsAbstract.lean` is `s ∫ q z` with
`s z = 1 − 𝖺 Y + [x ≤ d] (X − 1)/2`.

Main results: `MomentSetup.cheb1618` (`k_L (v − 1) ≤ (L − m_L) s u`) and
`MomentSetup.p_ge1618` (`3(v − 1)²/8 ≤ s u` when `v ≥ 1`), given `X(d) ≤ 1` when `d < L`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments

/-- **Chebyshev's inequality, in sign-change form**: if `∫₀^L g = 0`, `g ≤ 0` before `x₁` and
`g ≥ 0` after it, and the step function equal to `ζ₁` on `[0, d]` and to `ζ₂` on `(d, L]` is
nondecreasing, then `∫₀^d g ζ₁ + ∫_d^L g ζ₂ ≥ 0`. -/
theorem cheb_core {g ζ₁ ζ₂ : ℝ → ℝ} {d L x₁ : ℝ} (hd0 : 0 ≤ d) (hdL : d ≤ L) (hx₁0 : 0 ≤ x₁) (hx₁L : x₁ ≤ L)
    (hg : Continuous g) (h1 : Continuous ζ₁) (h2 : Continuous ζ₂)
    (hint : ∫ x in (0 : ℝ)..L, g x = 0)
    (hneg : ∀ x ∈ Icc 0 L, x ≤ x₁ → g x ≤ 0) (hpos : ∀ x ∈ Icc 0 L, x₁ ≤ x → 0 ≤ g x)
    (hm1 : MonotoneOn ζ₁ (Icc 0 d)) (hm2 : MonotoneOn ζ₂ (Icc d L))
    (hjump : d < L → ζ₁ d ≤ ζ₂ d) :
    0 ≤ (∫ x in (0 : ℝ)..d, g x * ζ₁ x) + ∫ x in d..L, g x * ζ₂ x := by
  set m := if x₁ ≤ d then ζ₁ x₁ else ζ₂ x₁ with hm
  have hz : ∀ x ∈ Icc 0 L, x = x₁ → g x = 0 := fun x hx e =>
    le_antisymm (hneg x hx e.le) (hpos x hx e.ge)
  have P1 : ∀ x ∈ Icc 0 d, 0 ≤ g x * (ζ₁ x - m) := by
    intro x hx
    have hxL : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hdL⟩
    rcases lt_trichotomy x x₁ with hl | he | hgt
    · have hgx := hneg x hxL hl.le
      have : ζ₁ x ≤ m := by
        by_cases hd : x₁ ≤ d
        · rw [hm, if_pos hd]; exact hm1 hx ⟨by linarith [hx.1], hd⟩ hl.le
        · rw [hm, if_neg hd]
          push Not at hd
          exact (hm1 hx ⟨hd0, le_rfl⟩ hx.2).trans ((hjump (hd.trans_le hx₁L)).trans
            (hm2 ⟨le_rfl, hdL⟩ ⟨hd.le, hx₁L⟩ hd.le))
      nlinarith
    · rw [hz x hxL he, zero_mul]
    · have hgx := hpos x hxL hgt.le
      have hd : x₁ ≤ d := hgt.le.trans hx.2
      have : m ≤ ζ₁ x := by
        rw [hm, if_pos hd]
        exact hm1 ⟨by linarith [hx.1], hd⟩ hx hgt.le
      nlinarith
  have P2 : d < L → ∀ x ∈ Icc d L, 0 ≤ g x * (ζ₂ x - m) := by
    intro hdl x hx
    have hxL : x ∈ Icc 0 L := ⟨hd0.trans hx.1, hx.2⟩
    rcases lt_trichotomy x x₁ with hl | he | hgt
    · have hgx := hneg x hxL hl.le
      have hd : ¬ x₁ ≤ d := fun h => by linarith [hx.1]
      have : ζ₂ x ≤ m := by
        rw [hm, if_neg hd]; exact hm2 hx ⟨by linarith [hx.1], hx₁L⟩ hl.le
      nlinarith
    · rw [hz x hxL he, zero_mul]
    · have hgx := hpos x hxL hgt.le
      have : m ≤ ζ₂ x := by
        by_cases hd : x₁ ≤ d
        · rw [hm, if_pos hd]
          exact (hm1 ⟨hx₁0, hd⟩ ⟨hd0, le_rfl⟩ hd).trans ((hjump hdl).trans
            (hm2 ⟨le_rfl, hdL⟩ hx hx.1))
        · rw [hm, if_neg hd]
          push Not at hd
          exact hm2 ⟨hd.le, hx₁L⟩ hx hgt.le
      nlinarith
  have i1 : (fun x => g x * ζ₁ x) = fun x => g x * (ζ₁ x - m) + m * g x := by
    funext x; ring
  have i2 : (fun x => g x * ζ₂ x) = fun x => g x * (ζ₂ x - m) + m * g x := by
    funext x; ring
  have hc1 : Continuous fun x => g x * (ζ₁ x - m) := by fun_prop
  have hc2 : Continuous fun x => g x * (ζ₂ x - m) := by fun_prop
  have hcg : Continuous fun x => m * g x := by fun_prop
  rw [i1, i2, integral_add (hc1.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
    integral_add (hc2.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
    integral_const_mul, integral_const_mul]
  have hsplit := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hg.intervalIntegrable 0 d)
    (hg.intervalIntegrable d L)
  rw [hint] at hsplit
  have A1 : 0 ≤ ∫ x in (0 : ℝ)..d, g x * (ζ₁ x - m) := integral_nonneg hd0 P1
  have A2 : 0 ≤ ∫ x in d..L, g x * (ζ₂ x - m) := by
    rcases eq_or_lt_of_le hdL with e | e
    · rw [e, integral_same]
    · exact integral_nonneg hdL (P2 e)
  have : m * (∫ x in (0 : ℝ)..d, g x) + m * ∫ x in d..L, g x = 0 := by
    rw [← mul_add, hsplit, mul_zero]
  linarith

/-- The product form behind the sign pattern: with `S = sin(x/2)`, `C = cos(x/2)`,
`A = sin(L/2)`, `B = cos(L/2)`,
`p K_L − q W_L = (AC − BS)/A² · (S (2A p − q B) − q A C)`. -/
theorem KW_factor {L : ℝ} (h0 : 0 < L) (h1 : L ≤ π) (p q x : ℝ) :
    p * KL L x - q * WL L x =
      (sin (L / 2) * cos (x / 2) - cos (L / 2) * sin (x / 2)) / sin (L / 2) ^ 2 *
        (sin (x / 2) * (2 * sin (L / 2) * p - q * cos (L / 2)) -
          q * sin (L / 2) * cos (x / 2)) := by
  have hA := (sin_half_pos h0 h1).ne'
  have hc := (one_sub_cos_pos h0 h1).ne'
  have e1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by rw [← sin_two_mul]; ring_nf
  have e2 : 1 - cos x = 2 * sin (x / 2) ^ 2 := one_sub_cos_eq x
  have e3 : 1 - cos L = 2 * sin (L / 2) ^ 2 := one_sub_cos_eq L
  have hx := sin_sq_add_cos_sq (x / 2)
  have hL := sin_sq_add_cos_sq (L / 2)
  have hW : WL L x = (sin (L / 2) ^ 2 - sin (x / 2) ^ 2) / sin (L / 2) ^ 2 := by
    rw [WL, show cos x - cos L = (1 - cos L) - (1 - cos x) by ring, e2, e3]
    field_simp
  rw [KL, hW, e1, e2]
  field_simp
  linear_combination (q * sin (L / 2) ^ 2) * hx - (q * sin (x / 2) ^ 2) * hL

/-- **The sign pattern of `p K_L − q W_L`** for `q > 0` on `[0, L]`, `L < π`: nonpositive up to
some `x₁ ∈ [0, L]` and nonnegative after it (since `K_L/W_L` increases). -/
theorem sign_pattern1618 {L p q : ℝ} (h0 : 0 < L) (h1 : L < π) (hq : 0 < q) :
    ∃ x₁ ∈ Icc 0 L, (∀ x ∈ Icc 0 L, x ≤ x₁ → p * KL L x - q * WL L x ≤ 0) ∧
      ∀ x ∈ Icc 0 L, x₁ ≤ x → 0 ≤ p * KL L x - q * WL L x := by
  have hpi := pi_pos
  set A := sin (L / 2) with hAdef
  set B := cos (L / 2) with hBdef
  have hA : 0 < A := sin_half_pos h0 h1.le
  set α := 2 * A * p - q * B with hα
  set β := q * A with hβ
  have hβ0 : 0 < β := mul_pos hq hA
  -- the prefactor is nonnegative, and vanishes at `x = L`
  have hpre : ∀ x ∈ Icc 0 L, 0 ≤ (A * cos (x / 2) - B * sin (x / 2)) / A ^ 2 := by
    intro x hx
    have e : A * cos (x / 2) - B * sin (x / 2) = sin ((L - x) / 2) := by
      rw [hAdef, hBdef, show (L - x) / 2 = L / 2 - x / 2 by ring, sin_sub]
    rw [e]
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1]))
      (sq_nonneg _)
  have hL0 : p * KL L L - q * WL L L = 0 := by
    rw [KL_self h0 h1.le, WL_self]; ring
  have hfac := KW_factor h0 h1.le p q
  have hC : ∀ x ∈ Icc 0 L, 0 < cos (x / 2) := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hS : ∀ x ∈ Icc 0 L, 0 ≤ sin (x / 2) := fun x hx =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
  by_cases hα0 : α ≤ 0
  · refine ⟨L, ⟨h0.le, le_rfl⟩, fun x hx _ => ?_, fun x hx hLx => ?_⟩
    · rw [hfac x]
      refine mul_nonpos_of_nonneg_of_nonpos (hpre x hx) ?_
      have := mul_nonpos_of_nonneg_of_nonpos (hS x hx) hα0
      have := mul_pos hβ0 (hC x hx)
      rw [← hα, ← hβ]
      linarith
    · rw [show x = L from le_antisymm hx.2 hLx, hL0]
  · push Not at hα0
    set x₀ := 2 * arctan (β / α) with hx₀
    have hx₀0 : 0 ≤ x₀ := by
      have := arctan_nonneg.mpr (div_pos hβ0 hα0).le; linarith
    -- for `x ∈ [0, L]`: the bracket is `cos(x/2) (α tan(x/2) − β)`
    have hbr : ∀ x ∈ Icc 0 L, sin (x / 2) * α - β * cos (x / 2) =
        cos (x / 2) * α * (tan (x / 2) - β / α) := by
      intro x hx
      rw [tan_eq_sin_div_cos]
      have := (hC x hx).ne'
      field_simp
    have htan : ∀ x ∈ Icc 0 L, (tan (x / 2) ≤ β / α ↔ x ≤ x₀) := by
      intro x hx
      have e : arctan (tan (x / 2)) = x / 2 :=
        arctan_tan (by linarith [hx.1]) (by linarith [hx.2])
      rw [← arctan_strictMono.le_iff_le, e, hx₀]
      constructor <;> intro h <;> linarith
    have htan2 : ∀ x ∈ Icc 0 L, (β / α ≤ tan (x / 2) ↔ x₀ ≤ x) := by
      intro x hx
      have e : arctan (tan (x / 2)) = x / 2 :=
        arctan_tan (by linarith [hx.1]) (by linarith [hx.2])
      rw [← arctan_strictMono.le_iff_le, e, hx₀]
      constructor <;> intro h <;> linarith
    refine ⟨min L x₀, ⟨le_min h0.le hx₀0, min_le_left _ _⟩, fun x hx hxx => ?_,
      fun x hx hxx => ?_⟩
    · rw [hfac x]
      refine mul_nonpos_of_nonneg_of_nonpos (hpre x hx) ?_
      have h' : sin (x / 2) * α - β * cos (x / 2) ≤ 0 := by
        rw [hbr x hx]
        have := (htan x hx).mpr (hxx.trans (min_le_right _ _))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hC x hx) hα0).le (by linarith)
      rw [hα, hβ] at h'
      linarith
    · rcases le_total L x₀ with hl | hl
      · rw [min_eq_left hl] at hxx
        rw [show x = L from le_antisymm hx.2 hxx, hL0]
      · rw [min_eq_right hl] at hxx
        rw [hfac x]
        refine mul_nonneg (hpre x hx) ?_
        have h' : 0 ≤ sin (x / 2) * α - β * cos (x / 2) := by
          rw [hbr x hx]
          have := (htan2 x hx).mpr hxx
          exact mul_nonneg (mul_pos (hC x hx) hα0).le (by linarith)
        rw [hα, hβ] at h'
        linarith

/-- Linearity of an interval integral in the weight. -/
theorem integral_lin_weight {K W f : ℝ → ℝ} (hK : Continuous K) (hW : Continuous W)
    (hf : Continuous f) (p r a b : ℝ) :
    ∫ x in a..b, (p * K x - r * W x) * f x =
      p * (∫ x in a..b, K x * f x) - r * ∫ x in a..b, W x * f x := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((by fun_prop : Continuous fun x => p * (K x * f x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => r * (W x * f x)).intervalIntegrable _ _)]
  congr 1; funext x; ring

namespace MomentSetup1955

variable {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
include h

/-- `Zs` is linear in the weight. -/
theorem Zs_lin {K W : ℝ → ℝ} (hK : Continuous K) (hW : Continuous W) (p r : ℝ) :
    Zs a L d X Y₁ Y₂ (fun x => p * K x - r * W x) =
      p * Zs a L d X Y₁ Y₂ K - r * Zs a L d X Y₁ Y₂ W := by
  have hP := h.cont_pw
  have hX := h.contX
  unfold Zs
  rw [integral_lin_weight hK hW (by fun_prop : Continuous fun x => 1 - a * pw d Y₁ Y₂ x),
    integral_lin_weight hK hW (by fun_prop : Continuous fun x => X x - 1)]
  ring

/-- `Zs` split at the cut: `Zs(q) = ∫₀^d q ζ₁ + ∫_d^L q ζ₂` with
`ζ₁ = 1 − 𝖺 Y₁ + (X − 1)/2` and `ζ₂ = 1 − 𝖺 Y₂` (so `Zs(q) = s ∫ q z`). -/
theorem Zs_split {q : ℝ → ℝ} (hq : Continuous q) :
    Zs a L d X Y₁ Y₂ q = (∫ x in (0 : ℝ)..d, q x * (1 - a * Y₁ x + (X x - 1) / 2)) +
      ∫ x in d..L, q x * (1 - a * Y₂ x) := by
  have hP := h.cont_pw
  have hX := h.contX
  have hY₁ := h.contY₁
  have hY₂ := h.contY₂
  unfold Zs
  rw [← integral_add_adjacent_intervals (b := d)
    ((by fun_prop : Continuous fun x => q x * (1 - a * pw d Y₁ Y₂ x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => q x * (1 - a * pw d Y₁ Y₂ x)).intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..d, q x * (1 - a * pw d Y₁ Y₂ x) =
      ∫ x in (0 : ℝ)..d, q x * (1 - a * Y₁ x) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le h.d_nonneg] at hx
    simp only [MomentSetup.pw_of_le hx.2]
  have e2 : ∫ x in d..L, q x * (1 - a * pw d Y₁ Y₂ x) = ∫ x in d..L, q x * (1 - a * Y₂ x) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le h.d_le] at hx
    simp only [h.pw_of_ge hx.1]
  have e3 : ∫ x in (0 : ℝ)..d, q x * (1 - a * Y₁ x + (X x - 1) / 2) =
      (∫ x in (0 : ℝ)..d, q x * (1 - a * Y₁ x)) + (1 / 2) * ∫ x in (0 : ℝ)..d, q x * (X x - 1) := by
    rw [← integral_const_mul, ← integral_add
      ((by fun_prop : Continuous fun x => q x * (1 - a * Y₁ x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => 1 / 2 * (q x * (X x - 1))).intervalIntegrable _ _)]
    congr 1; funext x; ring
  rw [e1, e2, e3]
  ring

/-- **Chebyshev's inequality for the first two moments** (proof of (16.18)):
`k_L (v − 1) ≤ (L − m_L) 𝗽`, i.e. `∫K_L · ∫W_L z ≤ ∫W_L · ∫K_L z`, written with `Zs = s ∫ · z`.
The hypothesis `X(d) ≤ 1` at a proper cut says that the jump of `z` at `d` is upward. -/
theorem cheb1618 (hXd : d < L → X d ≤ 1) :
    kL L * (s * (Y₁ 0 - 1)) ≤ (L - mL L) * (s ^ 2 * u) := by
  have hL0 := h.L_pos
  have hLπ : L < π := by linarith [h.L_lt, pi_pos]
  have hk : 0 < kL L := lt_of_lt_of_le (by positivity) (sixth_sq_le_kL hL0 hLπ.le)
  obtain ⟨x₁, hx₁, hneg, hpos⟩ := sign_pattern1618 (p := L - mL L) hL0 hLπ hk
  have hKc := continuous_KL L
  have hWc := continuous_WL L
  have hg : Continuous fun x => (L - mL L) * KL L x - kL L * WL L x := by fun_prop
  have hint : ∫ x in (0 : ℝ)..L, ((L - mL L) * KL L x - kL L * WL L x) = 0 := by
    rw [integral_sub ((hKc.const_mul _).intervalIntegrable _ _)
      ((hWc.const_mul _).intervalIntegrable _ _), integral_const_mul, integral_const_mul,
      integral_KL hL0 hLπ.le, integral_WL hL0 hLπ.le]
    ring
  have hX := h.contX
  have hY₁ := h.contY₁
  have hY₂ := h.contY₂
  have ha := h.a_nonneg
  have hanti := h.Y_anti
  have hm1 : MonotoneOn (fun x => 1 - a * Y₁ x + (X x - 1) / 2) (Icc 0 d) := by
    intro x hx y hy hxy
    have hY : Y₁ y ≤ Y₁ x := by
      have := hanti.antitoneOn ⟨hx.1, hx.2.trans h.d_le⟩ ⟨hy.1, hy.2.trans h.d_le⟩ hxy
      rwa [MomentSetup.pw_of_le hx.2, MomentSetup.pw_of_le hy.2] at this
    have hXm : X x ≤ X y := h.X_mono hx.1 hxy (by linarith [hy.2, h.d_le, h.L_le])
    have := mul_le_mul_of_nonneg_left hY ha
    simp only
    linarith
  have hm2 : MonotoneOn (fun x => 1 - a * Y₂ x) (Icc d L) := by
    intro x hx y hy hxy
    have hY : Y₂ y ≤ Y₂ x := by
      have := hanti.antitoneOn ⟨h.d_nonneg.trans hx.1, hx.2⟩ ⟨h.d_nonneg.trans hy.1, hy.2⟩ hxy
      rwa [h.pw_of_ge hx.1, h.pw_of_ge hy.1] at this
    have := mul_le_mul_of_nonneg_left hY ha
    simp only
    linarith
  have hjump : d < L → (fun x => 1 - a * Y₁ x + (X x - 1) / 2) d ≤ (fun x => 1 - a * Y₂ x) d := by
    intro hdl
    have := hXd hdl
    simp only [h.junction]
    linarith
  have hC := cheb_core h.d_nonneg h.d_le hx₁.1 hx₁.2 hg (by fun_prop) (by fun_prop) hint hneg hpos
    hm1 hm2 hjump
  rw [← Zs_split h hg, Zs_lin h hKc hWc, h.bridge_KL, h.bridge_WL] at hC
  linarith

/-- **(16.18)**: if `v ≥ 1`, then `𝗽 = s u ≥ 3 (v − 1)²/8`. It combines Chebyshev's
inequality with `k_L ≥ L²/6`, `∫ W_L = L − m_L ≤ 2L/3` and `v − 1 ≤ 2L/3`. -/
theorem p_ge1618 (hXd : d < L → X d ≤ 1) (hv : 1 ≤ Y₁ 0) :
    3 / 8 * (Y₁ 0 - 1) ^ 2 ≤ s * u := by
  have hL0 := h.L_pos
  have hLπ : L < π := by linarith [h.L_lt, pi_pos]
  have hC := cheb1618 h hXd
  have hk := sixth_sq_le_kL hL0 hLπ.le
  have hm := third_le_mL hL0 hLπ.le
  have hs := h.s_pos
  have hs1 := h.s_le
  have hu := h.u_pos
  have hvs := h.v_sharp
  have ha := h.a_nonneg
  have hsa := h.sa
  -- `(1 - a)/s ≤ 1`
  have h1a : (1 - a) / s ≤ 1 := by
    rw [div_le_one hs]
    nlinarith [h.a_lt]
  have hv2 : Y₁ 0 - 1 ≤ 2 / 3 * L := by
    have : 2 / 3 * L * ((1 - a) / s) ≤ 2 / 3 * L := by
      have := mul_le_mul_of_nonneg_left h1a (show 0 ≤ 2 / 3 * L by linarith)
      linarith
    linarith
  set w := Y₁ 0 - 1 with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hsu : 0 ≤ s ^ 2 * u := by positivity
  -- `L²/6 · s w ≤ k_L s w ≤ (L − m_L) s² u ≤ (2L/3) s² u`
  have h1 : L ^ 2 / 6 * (s * w) ≤ 2 * L / 3 * (s ^ 2 * u) := by
    have a1 : L ^ 2 / 6 * (s * w) ≤ kL L * (s * w) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have a2 : (L - mL L) * (s ^ 2 * u) ≤ 2 * L / 3 * (s ^ 2 * u) :=
      mul_le_mul_of_nonneg_right (by linarith) hsu
    linarith
  -- divide by `s L / 6`: `L w ≤ 4 s u`
  have h2 : L * w ≤ 4 * (s * u) := by
    have : s * L * (L * w - 4 * (s * u)) ≤ 0 := by nlinarith
    have hsL : 0 < s * L := mul_pos hs hL0
    by_contra hc; push Not at hc
    have := mul_pos hsL (show 0 < L * w - 4 * (s * u) by linarith)
    linarith
  nlinarith

end MomentSetup1955

end AngledSofa.Obtuse.PatternI
