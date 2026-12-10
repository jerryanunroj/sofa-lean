import SofaProof.Paper.Ch09_T962
import SofaProof.Paper.Ch08_L844

/-!
# Corollary 9.6.3 (Rigidity of the triple functional), general form

**Corollary 9.6.3.** For `0 < θ < π`, let two triples satisfy the end conditions (9.3) and the
identity (9.4). If the second variation vanishes, their support differences are, for some
`v ∈ ℝ`,

  `x = v sin(θ − t)`,  `y = −v sin t`,  `ϖ = −v sin(θ − t)`,  `ϱ = v sin t`.

In particular two maximizers on any convex class with this identity have caps differing by a
horizontal translation.

The triples enter through their support data `(a, b, p, r)`; the identity (9.4) holds for all
Lipschitz data with (9.3) and all cuts `0 < φ < χ < θ < π` (Theorem 9.6.2, `thm962`,
`thm962_data`). The formulas hold where the data live: `x`, `y` on `[0, θ]`, `ϖ` on `[φ, θ]`,
`ϱ` on `[0, χ]`.

* `cor963_diff`: if `N = −d²/dλ² Q_θ(x_λ) = 0` (`thm962NQ`) for Lipschitz differences with the
  end conditions, then the four formulas hold;
* `cor963`: **Corollary 9.6.3** for two sets of Lipschitz data with (9.3): if the second
  derivative of `λ ↦ Q_θ(x_λ)` (the expression of Proposition 9.6.1, `thm962Q`) vanishes at some
  `λ`, the support differences are given by the four formulas;
* `cor963_max`: two maximizers of `Q_θ` over any convex set of data have differences given by the
  four formulas;
* `cor963_caps`: if moreover the data of the caps are the support data `h_K ∘ α`, `h_K ∘ β` of
  two θ-caps (`Acute.IsCapθ θ θ`, any `0 < θ < π`), the caps differ by a horizontal
  translation: `K₁ = K₀ + (v, 0)`.

The proof is the printed one: fix the split `m = φ`; the height square gives `w₂(φ) = 0`, and
the vanishing squares on `[φ, χ]` make the displacement constant and horizontal there
(Lemma 8.4.4, `lemma844_proj`). Subtracting it, the remaining vanishing squares say that
`x/sin(θ − t)`, `y/sin t`, `ϖ/sin(θ − t)` and `ϱ/sin t` are constant on the remaining
intervals, hence zero by continuity at the cuts and (9.3).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open AngledSofa.Acute AngledSofa.Acute.Conc96.Sq
open scoped RealInnerProductSpace Interval

variable {θ φ χ : ℝ}

/-! ## One-dimensional tools -/

/-- A square with zero integral vanishes almost everywhere. -/
theorem cor963_ae_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable (fun t => g t ^ 2) volume a b) (h0 : ∫ t in a..b, g t ^ 2 = 0) :
    ∀ᵐ t, t ∈ Ioo a b → g t = 0 := by
  have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
    (ae_of_all _ fun t => sq_nonneg (g t)) hi).1 h0
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h
  filter_upwards [h] with t ht ht'
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (ht (Ioo_subset_Ioc_self ht'))

/-- The integrating factor `1/sin(c − t)`: if `f = g + w` (`g` Lipschitz, `w` smooth) satisfies
`f' + f cot(c − t) = 0` a.e. between `t₀` and `t`, with `sin(c − ·) ≠ 0` there, and
`f(t₀) = 0`, then `f(t) = 0`. -/
theorem cor963_zeroR {g w w' : ℝ → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    (hwc : ContDiff ℝ 1 w) (hw : ∀ z, HasDerivAt w (w' z) z) {c t t₀ : ℝ}
    (hsin : ∀ z ∈ uIcc t t₀, sin (c - z) ≠ 0)
    (hode : ∀ᵐ z, z ∈ Ioo (min t t₀) (max t t₀) →
      (deriv g z + w' z) + (g z + w z) * (cos (c - z) / sin (c - z)) = 0)
    (h0 : g t₀ + w t₀ = 0) : g t + w t = 0 := by
  set lo := min t t₀
  set hi := max t t₀
  have hle : lo ≤ hi := min_le_max
  have hsub : Icc lo hi = uIcc t t₀ := rfl
  have hfac : AbsolutelyContinuousOnInterval (fun z => g z + w z) lo hi :=
    (ac_of_lipschitz hg lo hi).fun_add hwc.contDiffOn.absolutelyContinuousOnInterval
  have hne : ∀ z ∈ Icc lo hi, sin (c - z) ≠ 0 := fun z hz => hsin z hz
  have key := Fn.eq_mul_of_ac (g := fun z => g z + w z) (h := fun z => (sin (c - z))⁻¹)
    (g' := fun z => deriv g z + w' z) (h' := fun z => cos (c - z) / sin (c - z) ^ 2) hle hfac
    (Fn.ac_inv_sin_sub hle hne)
    (by
      filter_upwards [hg.ae_differentiableAt] with z hz _
      exact hz.hasDerivAt.add (hw z))
    (fun z hz => by
      have hs := hne z (Ioo_subset_Icc_self hz)
      refine ((((hasDerivAt_id z).const_sub c).sin).inv hs).congr_deriv ?_
      simp only [id]; field_simp)
    (by
      filter_upwards [hode] with z hz hz'
      have hs := hne z (Ioo_subset_Icc_self hz')
      have e := hz hz'
      field_simp
      field_simp at e
      linear_combination e)
  rcases le_total t t₀ with h | h
  · have elo : lo = t := min_eq_left h
    have ehi : hi = t₀ := max_eq_right h
    rw [elo, ehi, h0, zero_mul] at key
    have hs := hsin t ⟨by simp [h], by simp [h]⟩
    exact (mul_eq_zero.1 key).resolve_right (inv_ne_zero hs)
  · have elo : lo = t₀ := min_eq_right h
    have ehi : hi = t := max_eq_left h
    rw [elo, ehi, h0, zero_mul] at key
    have hs := hsin t ⟨by simp [h], by simp [h]⟩
    exact (mul_eq_zero.1 key.symm).resolve_right (inv_ne_zero hs)

/-- The integrating factor `1/sin t`: if `f = g + w` satisfies `f' − f cot t = 0` a.e. between
`t₀` and `t`, with `sin ≠ 0` there, and `f(t₀) = 0`, then `f(t) = 0`. -/
theorem cor963_zeroL {g w w' : ℝ → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    (hwc : ContDiff ℝ 1 w) (hw : ∀ z, HasDerivAt w (w' z) z) {t t₀ : ℝ}
    (hsin : ∀ z ∈ uIcc t t₀, sin z ≠ 0)
    (hode : ∀ᵐ z, z ∈ Ioo (min t t₀) (max t t₀) →
      (deriv g z + w' z) - (g z + w z) * (cos z / sin z) = 0)
    (h0 : g t₀ + w t₀ = 0) : g t + w t = 0 := by
  set lo := min t t₀
  set hi := max t t₀
  have hle : lo ≤ hi := min_le_max
  have hfac : AbsolutelyContinuousOnInterval (fun z => g z + w z) lo hi :=
    (ac_of_lipschitz hg lo hi).fun_add hwc.contDiffOn.absolutelyContinuousOnInterval
  have hne : ∀ z ∈ Icc lo hi, sin z ≠ 0 := fun z hz => hsin z hz
  have key := Fn.eq_mul_of_ac (g := fun z => g z + w z) (h := fun z => (sin z)⁻¹)
    (g' := fun z => deriv g z + w' z) (h' := fun z => -cos z / sin z ^ 2) hle hfac
    (Fn.ac_inv_sin hle hne)
    (by
      filter_upwards [hg.ae_differentiableAt] with z hz _
      exact hz.hasDerivAt.add (hw z))
    (fun z hz => ((hasDerivAt_sin z).inv (hne z (Ioo_subset_Icc_self hz))).congr_deriv
      (by ring))
    (by
      filter_upwards [hode] with z hz hz'
      have hs := hne z (Ioo_subset_Icc_self hz')
      have e := hz hz'
      field_simp
      field_simp at e
      linear_combination e)
  rcases le_total t t₀ with h | h
  · have elo : lo = t := min_eq_left h
    have ehi : hi = t₀ := max_eq_right h
    rw [elo, ehi, h0, zero_mul] at key
    have hs := hsin t ⟨by simp [h], by simp [h]⟩
    exact (mul_eq_zero.1 key).resolve_right (inv_ne_zero hs)
  · have elo : lo = t₀ := min_eq_right h
    have ehi : hi = t := max_eq_left h
    rw [elo, ehi, h0, zero_mul] at key
    have hs := hsin t ⟨by simp [h], by simp [h]⟩
    exact (mul_eq_zero.1 key.symm).resolve_right (inv_ne_zero hs)

theorem cor963_mem_uIcc {t t₀ a b : ℝ} (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    uIcc t t₀ ⊆ Icc a b := uIcc_subset_Icc ht ht₀

theorem cor963_Ioo_sub {t t₀ a b : ℝ} (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    Ioo (min t t₀) (max t t₀) ⊆ Ioo a b := fun _ hz =>
  ⟨lt_of_le_of_lt (le_min ht.1 ht₀.1) hz.1, lt_of_lt_of_le hz.2 (max_le ht.2 ht₀.2)⟩

/-! ## The rigidity on the differences -/

variable {Lx Ly Lp Lr : NNReal}

/-- **Corollary 9.6.3** for the support differences: for `0 < φ < χ < θ < π` and Lipschitz
`x, y, ϖ, ϱ` with the end conditions (9.3), if `N = −d²/dλ² Q_θ(x_λ) ≤ 0` (so `N = 0` by the
sum of squares (9.4)) then for some `v`,
`x = v sin(θ − t)`, `y = −v sin t` on `[0, θ]`, `ϖ = −v sin(θ − t)` on `[φ, θ]` and
`ϱ = v sin t` on `[0, χ]`. -/
theorem cor963_diff (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π) {x y ϖ ϱ : ℝ → ℝ}
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ χ = -y χ)
    (hN : thm962NQ θ φ χ x y ϖ ϱ ≤ 0) :
    ∃ v : ℝ, (∀ t ∈ Icc 0 θ, x t = v * sin (θ - t) ∧ y t = -(v * sin t)) ∧
      (∀ t ∈ Icc φ θ, ϖ t = -(v * sin (θ - t))) ∧ (∀ t ∈ Icc 0 χ, ϱ t = v * sin t) := by
  have hpi := pi_pos
  have hθ0 : 0 < θ := by linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ
  have hsin : ∀ z, 0 < z → z < π → sin z ≠ 0 := fun z h1 h2 => (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  obtain ⟨-, i2, i3, i4, i5, i6, i7, i8, hId⟩ :=
    thm962 hφ0 hφχ hχθ hθ hx hy hp hr hxθ hy0 hpθ hpφ hr0 hrχ (m := φ) ⟨le_rfl, hφχ.le⟩
  rw [intervalIntegral.integral_same, zero_add, thm962Sigma] at hId
  -- every term is nonnegative, hence zero
  have nn : ∀ {a b : ℝ} (f : ℝ → ℝ), a ≤ b → 0 ≤ ∫ t in a..b, f t ^ 2 := fun f hab =>
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg (f t)
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hsθφ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hH : 0 ≤ sin θ * ((x φ * sin φ + y φ * sin (θ - φ)) / sin θ) ^ 2 / (sin φ * sin (θ - φ)) :=
    div_nonneg (mul_nonneg hs.le (sq_nonneg _)) (mul_pos hsφ hsθφ).le
  have n2 := nn (fun t => deriv y t + (x t - cos θ * y t) / sin θ) hφχ.le
  have n3 := nn (fun t => deriv x t + x t * gR θ t) hφ0.le
  have n4 := nn (fun t => deriv x t + x t * gR θ t) (by linarith : φ ≤ θ)
  have n5 := nn (fun t => deriv ϖ t + ϖ t * gR θ t) (by linarith : φ ≤ θ)
  have n6 := nn (fun t => deriv y t - y t * gL 0 t) hφ0.le
  have n7 := nn (fun t => deriv y t - y t * gL 0 t) hχθ.le
  have n8 := nn (fun t => deriv ϱ t - ϱ t * gL 0 t) (by linarith : (0:ℝ) ≤ χ)
  have z2 : (∫ t in φ..χ, (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) = 0 := by linarith
  have z3 : (∫ t in (0:ℝ)..φ, (deriv x t + x t * gR θ t) ^ 2) = 0 := by linarith
  have z4 : (∫ t in φ..θ, (deriv x t + x t * gR θ t) ^ 2) = 0 := by linarith
  have z5 : (∫ t in φ..θ, (deriv ϖ t + ϖ t * gR θ t) ^ 2) = 0 := by linarith
  have z6 : (∫ t in (0:ℝ)..φ, (deriv y t - y t * gL 0 t) ^ 2) = 0 := by linarith
  have z7 : (∫ t in χ..θ, (deriv y t - y t * gL 0 t) ^ 2) = 0 := by linarith
  have z8 : (∫ t in (0:ℝ)..χ, (deriv ϱ t - ϱ t * gL 0 t) ^ 2) = 0 := by linarith
  have zH : sin θ * ((x φ * sin φ + y φ * sin (θ - φ)) / sin θ) ^ 2 /
      (sin φ * sin (θ - φ)) = 0 := by linarith
  have a2 := cor963_ae_zero hφχ.le i2 z2
  have a3 := cor963_ae_zero hφ0.le i3 z3
  have a4 := cor963_ae_zero (by linarith) i4 z4
  have a5 := cor963_ae_zero (by linarith) i5 z5
  have a6 := cor963_ae_zero hφ0.le i6 z6
  have a7 := cor963_ae_zero hχθ.le i7 z7
  have a8 := cor963_ae_zero (by linarith) i8 z8
  -- the height at the split
  have hw2 : x φ * sin φ + y φ * sin (θ - φ) = 0 := by
    have h1 := (div_eq_zero_iff.1 zH).resolve_right (mul_pos hsφ hsθφ).ne'
    have h2 := (mul_eq_zero.1 h1).resolve_left hs.ne'
    have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    exact (div_eq_zero_iff.1 h3).resolve_right hs.ne'
  -- Lemma 8.4.4 on `[φ, χ]` with the split `m = φ`
  obtain ⟨v, hv⟩ := lemma844_proj hθ0 hθ hφ0.le le_rfl hφχ.le hχθ.le hφχ
    (ac_of_lipschitz hx φ χ) (ac_of_lipschitz hy φ χ) hw2
    (ae_of_all _ fun t ht => absurd ht.2 (not_lt.2 ht.1.le))
    (by
      filter_upwards [a4, a2] with t h4 h2 ht
      refine ⟨?_, ?_⟩
      · have := h4 ⟨ht.1, ht.2.trans hχθ⟩
        simpa only [gR] using this
      · have := h2 ht
        have e : (cos θ * y t - x t) / sin θ = -((x t - cos θ * y t) / sin θ) := by ring
        linarith)
  -- the smooth comparison functions
  have dR : ∀ z, HasDerivAt (fun t => -(v * sin (θ - t))) (v * cos (θ - z)) z := fun z => by
    have := (((hasDerivAt_id z).const_sub θ).sin.const_mul v).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  have cR : ContDiff ℝ 1 (fun t => -(v * sin (θ - t))) := by fun_prop
  have dR' : ∀ z, HasDerivAt (fun t => v * sin (θ - t)) (-(v * cos (θ - z))) z := fun z => by
    have := ((hasDerivAt_id z).const_sub θ).sin.const_mul v
    refine this.congr_deriv ?_
    simp only [id]; ring
  have cR' : ContDiff ℝ 1 (fun t => v * sin (θ - t)) := by fun_prop
  have dL : ∀ z, HasDerivAt (fun t => v * sin t) (v * cos z) z := fun z =>
    (hasDerivAt_sin z).const_mul v
  have cL : ContDiff ℝ 1 (fun t => v * sin t) := by fun_prop
  have dL' : ∀ z, HasDerivAt (fun t => -(v * sin t)) (-(v * cos z)) z := fun z =>
    ((hasDerivAt_sin z).const_mul v).neg
  have cL' : ContDiff ℝ 1 (fun t => -(v * sin t)) := by fun_prop
  -- `x` on `[0, θ]`
  have hxall : ∀ t ∈ Icc 0 θ, x t = v * sin (θ - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hxθ, sub_self, sin_zero, mul_zero]
    have hφI : φ ∈ Icc 0 (max t φ) := ⟨hφ0.le, le_max_right _ _⟩
    have htI : t ∈ Icc 0 (max t φ) := ⟨ht.1, le_max_left _ _⟩
    have hmax : max t φ < θ := max_lt h (by linarith)
    have key := cor963_zeroR (c := θ) (t := t) (t₀ := φ) hx cR dR
      (fun z hz => by
        have hz' := cor963_mem_uIcc htI hφI hz
        exact hsin _ (by linarith [hz'.2]) (by linarith [hz'.1]))
      (by
        filter_upwards [a3, a4, (countable_singleton φ).ae_notMem volume] with z h3 h4 hzφ hz
        have hz' := cor963_Ioo_sub htI hφI hz
        have hsz : sin (θ - z) ≠ 0 := hsin _ (by linarith [hz'.2]) (by linarith [hz'.1])
        have e : deriv x z + x z * gR θ z = 0 := by
          rcases lt_or_gt_of_ne (fun h => hzφ (mem_singleton_iff.2 h)) with h' | h'
          · exact h3 ⟨hz'.1, h'⟩
          · exact h4 ⟨h', hz'.2.trans hmax⟩
        simp only [gR] at e
        field_simp
        field_simp at e
        linear_combination e)
      (by have := (hv φ ⟨le_rfl, hφχ.le⟩).1; linarith)
    linarith
  -- `y` on `[0, θ]`
  have hyall : ∀ t ∈ Icc 0 θ, y t = -(v * sin t) := by
    intro t ht
    rcases le_or_gt t φ with h | h
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0, hy0, sin_zero, mul_zero, neg_zero]
      have hφI : φ ∈ Icc t φ := ⟨h, le_rfl⟩
      have htI : t ∈ Icc t φ := ⟨le_rfl, h⟩
      have key := cor963_zeroL (t := t) (t₀ := φ) hy cL dL
        (fun z hz => by
          have hz' := cor963_mem_uIcc htI hφI hz
          exact hsin _ (by linarith [hz'.1]) (by linarith [hz'.2]))
        (by
          filter_upwards [a6] with z h6 hz
          have hz' := cor963_Ioo_sub htI hφI hz
          have hsz : sin z ≠ 0 := hsin _ (by linarith [hz'.1]) (by linarith [hz'.2])
          have e := h6 ⟨h0.trans hz'.1, hz'.2⟩
          simp only [gL, sub_zero] at e
          field_simp
          field_simp at e
          linear_combination e)
        (by have := (hv φ ⟨le_rfl, hφχ.le⟩).2; linarith)
      linarith
    rcases le_or_gt t χ with h' | h'
    · exact (hv t ⟨h.le, h'⟩).2
    have hχI : χ ∈ Icc χ t := ⟨le_rfl, h'.le⟩
    have htI : t ∈ Icc χ t := ⟨h'.le, le_rfl⟩
    have key := cor963_zeroL (t := t) (t₀ := χ) hy cL dL
      (fun z hz => by
        have hz' := cor963_mem_uIcc htI hχI hz
        exact hsin _ (by linarith [hz'.1]) (by linarith [hz'.2, ht.2]))
      (by
        filter_upwards [a7] with z h7 hz
        have hz' := cor963_Ioo_sub htI hχI hz
        have hsz : sin z ≠ 0 := hsin _ (by linarith [hz'.1]) (by linarith [hz'.2, ht.2])
        have e := h7 ⟨hz'.1, hz'.2.trans_le ht.2⟩
        simp only [gL, sub_zero] at e
        field_simp
        field_simp at e
        linear_combination e)
      (by have := (hv χ ⟨hφχ.le, le_rfl⟩).2; linarith)
    linarith
  refine ⟨v, fun t ht => ⟨hxall t ht, hyall t ht⟩, ?_, ?_⟩
  -- `ϖ` on `[φ, θ]`
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hpθ, sub_self, sin_zero, mul_zero, neg_zero]
    have hφI : φ ∈ Icc φ t := ⟨le_rfl, ht.1⟩
    have htI : t ∈ Icc φ t := ⟨ht.1, le_rfl⟩
    have key := cor963_zeroR (c := θ) (t := t) (t₀ := φ) hp cR' dR'
      (fun z hz => by
        have hz' := cor963_mem_uIcc htI hφI hz
        exact hsin _ (by linarith [hz'.2]) (by linarith [hz'.1]))
      (by
        filter_upwards [a5] with z h5 hz
        have hz' := cor963_Ioo_sub htI hφI hz
        have hsz : sin (θ - z) ≠ 0 := hsin _ (by linarith [hz'.2]) (by linarith [hz'.1])
        have e := h5 ⟨hz'.1, hz'.2.trans h⟩
        simp only [gR] at e
        field_simp
        field_simp at e
        linear_combination e)
      (by rw [hpφ, hxall φ ⟨hφ0.le, by linarith⟩]; ring)
    linarith
  -- `ϱ` on `[0, χ]`
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hr0, sin_zero, mul_zero]
    have hχI : χ ∈ Icc t χ := ⟨ht.2, le_rfl⟩
    have htI : t ∈ Icc t χ := ⟨le_rfl, ht.2⟩
    have key := cor963_zeroL (t := t) (t₀ := χ) hr cL' dL'
      (fun z hz => by
        have hz' := cor963_mem_uIcc htI hχI hz
        exact hsin _ (by linarith [hz'.1]) (by linarith [hz'.2]))
      (by
        filter_upwards [a8] with z h8 hz
        have hz' := cor963_Ioo_sub htI hχI hz
        have hsz : sin z ≠ 0 := hsin _ (by linarith [hz'.1]) (by linarith [hz'.2])
        have e := h8 ⟨h.trans hz'.1, hz'.2⟩
        simp only [gL, sub_zero] at e
        field_simp
        field_simp at e
        linear_combination e)
      (by rw [hrχ, hyall χ ⟨by linarith, hχθ.le⟩]; ring)
    linarith

/-! ## Corollary 9.6.3 for two sets of data -/

variable {a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ : ℝ → ℝ} {La₀ Lb₀ Lp₀ Lr₀ La₁ Lb₁ Lp₁ Lr₁ : NNReal}

/-- The end conditions (9.3) for a set of support data `(a, b, p, r)`. -/
def Cor963End (θ φ χ : ℝ) (a b p r : ℝ → ℝ) : Prop :=
  a θ = 1 ∧ b 0 = 1 ∧ p φ = 1 - a φ ∧ p θ = 0 ∧ r χ = 1 - b χ ∧ r 0 = 0

/-- The conclusion of Corollary 9.6.3: `x = v sin(θ − t)`, `y = −v sin t` on `[0, θ]`,
`ϖ = −v sin(θ − t)` on `[φ, θ]`, `ϱ = v sin t` on `[0, χ]`, for `x = a₁ − a₀`, `y = b₁ − b₀`,
`ϖ = p₁ − p₀`, `ϱ = r₁ − r₀`. -/
def Cor963Formulas (θ φ χ : ℝ) (a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ : ℝ → ℝ) : Prop :=
  ∃ v : ℝ, (∀ t ∈ Icc 0 θ, a₁ t - a₀ t = v * sin (θ - t) ∧ b₁ t - b₀ t = -(v * sin t)) ∧
    (∀ t ∈ Icc φ θ, p₁ t - p₀ t = -(v * sin (θ - t))) ∧ (∀ t ∈ Icc 0 χ, r₁ t - r₀ t = v * sin t)

/-- The functional of Proposition 9.6.1 along the linear interpolation `x_λ` of two sets of
data. -/
def cor963Path (θ φ χ : ℝ) (a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ : ℝ → ℝ) (l : ℝ) : ℝ :=
  thm962Q θ φ χ (fun t => a₀ t + l * (a₁ t - a₀ t)) (fun t => b₀ t + l * (b₁ t - b₀ t))
    (fun t => p₀ t + l * (p₁ t - p₀ t)) (fun t => r₀ t + l * (r₁ t - r₀ t))

theorem cor963_diff_of_le (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    (ha₀ : LipschitzWith La₀ a₀) (hb₀ : LipschitzWith Lb₀ b₀) (hp₀ : LipschitzWith Lp₀ p₀)
    (hr₀ : LipschitzWith Lr₀ r₀) (ha₁ : LipschitzWith La₁ a₁) (hb₁ : LipschitzWith Lb₁ b₁)
    (hp₁ : LipschitzWith Lp₁ p₁) (hr₁ : LipschitzWith Lr₁ r₁)
    (e₀ : Cor963End θ φ χ a₀ b₀ p₀ r₀) (e₁ : Cor963End θ φ χ a₁ b₁ p₁ r₁)
    (hN : thm962NQ θ φ χ (fun t => a₁ t - a₀ t) (fun t => b₁ t - b₀ t) (fun t => p₁ t - p₀ t)
      (fun t => r₁ t - r₀ t) ≤ 0) :
    Cor963Formulas θ φ χ a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ := by
  obtain ⟨a0θ, b00, p0φ, p0θ, r0χ, r00⟩ := e₀
  obtain ⟨a1θ, b10, p1φ, p1θ, r1χ, r10⟩ := e₁
  exact cor963_diff hφ0 hφχ hχθ hθ (ha₁.sub ha₀) (hb₁.sub hb₀) (hp₁.sub hp₀) (hr₁.sub hr₀)
    (by simp [a0θ, a1θ]) (by simp [b00, b10]) (by simp [p0θ, p1θ])
    (by simp only [p0φ, p1φ]; ring) (by simp [r00, r10]) (by simp only [r0χ, r1χ]; ring) hN

/-- **Corollary 9.6.3 (Rigidity of the triple functional)**, for `0 < φ < χ < θ < π` and two
sets of Lipschitz support data with the end conditions (9.3), which satisfy the identity (9.4)
by Theorem 9.6.2: if the second variation of `λ ↦ Q_θ(x_λ)` vanishes (at some, hence every,
`λ`), the support differences are `x = v sin(θ − t)`, `y = −v sin t`, `ϖ = −v sin(θ − t)`,
`ϱ = v sin t`. -/
theorem cor963 (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    (ha₀ : LipschitzWith La₀ a₀) (hb₀ : LipschitzWith Lb₀ b₀) (hp₀ : LipschitzWith Lp₀ p₀)
    (hr₀ : LipschitzWith Lr₀ r₀) (ha₁ : LipschitzWith La₁ a₁) (hb₁ : LipschitzWith Lb₁ b₁)
    (hp₁ : LipschitzWith Lp₁ p₁) (hr₁ : LipschitzWith Lr₁ r₁)
    (e₀ : Cor963End θ φ χ a₀ b₀ p₀ r₀) (e₁ : Cor963End θ φ χ a₁ b₁ p₁ r₁) {l : ℝ}
    (h0 : deriv (deriv (cor963Path θ φ χ a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁)) l = 0) :
    Cor963Formulas θ φ χ a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  have hd := thm962_deriv2 (φ := φ) (χ := χ) hs ha₀ hb₀ hp₀ hr₀ (ha₁.sub ha₀) (hb₁.sub hb₀)
    (hp₁.sub hp₀) (hr₁.sub hr₀) l
  have hN := hd.deriv
  rw [show (fun l => thm962Q θ φ χ (fun t => a₀ t + l * (a₁ t - a₀ t))
      (fun t => b₀ t + l * (b₁ t - b₀ t)) (fun t => p₀ t + l * (p₁ t - p₀ t))
      (fun t => r₀ t + l * (r₁ t - r₀ t))) = cor963Path θ φ χ a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ from rfl,
    h0] at hN
  exact cor963_diff_of_le hφ0 hφχ hχθ hθ ha₀ hb₀ hp₀ hr₀ ha₁ hb₁ hp₁ hr₁ e₀ e₁ (by linarith)

/-- The data of Proposition 9.6.1 as a point of the vector space `(ℝ → ℝ)⁴`. -/
abbrev Cor963Data := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

/-- `Q_θ` (the expression of Proposition 9.6.1) on a point of `(ℝ → ℝ)⁴`. -/
def cor963Q (θ φ χ : ℝ) (d : Cor963Data) : ℝ := thm962Q θ φ χ d.1 d.2.1 d.2.2.1 d.2.2.2

/-- **Corollary 9.6.3**, "in particular" (support data): two maximizers of `Q_θ` on any convex
class of data, both Lipschitz with the end conditions (9.3), have support differences
`x = v sin(θ − t)`, `y = −v sin t`, `ϖ = −v sin(θ − t)`, `ϱ = v sin t`. -/
theorem cor963_max (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    {S : Set Cor963Data} (hS : Convex ℝ S)
    (ha₀ : LipschitzWith La₀ a₀) (hb₀ : LipschitzWith Lb₀ b₀) (hp₀ : LipschitzWith Lp₀ p₀)
    (hr₀ : LipschitzWith Lr₀ r₀) (ha₁ : LipschitzWith La₁ a₁) (hb₁ : LipschitzWith Lb₁ b₁)
    (hp₁ : LipschitzWith Lp₁ p₁) (hr₁ : LipschitzWith Lr₁ r₁)
    (e₀ : Cor963End θ φ χ a₀ b₀ p₀ r₀) (e₁ : Cor963End θ φ χ a₁ b₁ p₁ r₁)
    (h₀S : (a₀, b₀, p₀, r₀) ∈ S) (h₁S : (a₁, b₁, p₁, r₁) ∈ S)
    (hmax₀ : IsMaxOn (cor963Q θ φ χ) S (a₀, b₀, p₀, r₀))
    (hmax₁ : IsMaxOn (cor963Q θ φ χ) S (a₁, b₁, p₁, r₁)) :
    Cor963Formulas θ φ χ a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  obtain ⟨B, hB⟩ := thm962_second_variation (φ := φ) (χ := χ) hs ha₀ hb₀ hp₀ hr₀ (ha₁.sub ha₀)
    (hb₁.sub hb₀) (hp₁.sub hp₀) (hr₁.sub hr₀)
  set N := thm962NQ θ φ χ (fun t => a₁ t - a₀ t) (fun t => b₁ t - b₀ t) (fun t => p₁ t - p₀ t)
    (fun t => r₁ t - r₀ t)
  -- the segment point at `λ`
  have hseg : ∀ l ∈ Icc (0:ℝ) 1, cor963Q θ φ χ ((1 - l) • (a₀, b₀, p₀, r₀) + l • (a₁, b₁, p₁, r₁)) =
      thm962Q θ φ χ (fun t => a₀ t + l * (a₁ t - a₀ t)) (fun t => b₀ t + l * (b₁ t - b₀ t))
        (fun t => p₀ t + l * (p₁ t - p₀ t)) (fun t => r₀ t + l * (r₁ t - r₀ t)) := by
    intro l _
    unfold cor963Q
    congr 1 <;> funext t <;> simp <;> ring
  have hmem : ∀ l ∈ Icc (0:ℝ) 1, (1 - l) • (a₀, b₀, p₀, r₀) + l • (a₁, b₁, p₁, r₁) ∈ S :=
    fun l hl => hS h₀S h₁S (by linarith [hl.2]) hl.1 (by ring)
  have hQ0 : thm962Q θ φ χ a₀ b₀ p₀ r₀ = cor963Q θ φ χ (a₀, b₀, p₀, r₀) := rfl
  have hle : ∀ l ∈ Icc (0:ℝ) 1, B * l - (1 / 2) * N * l ^ 2 ≤ 0 := by
    intro l hl
    have h1 := hmax₀ (hmem l hl)
    simp only [mem_ofPred_eq] at h1
    rw [hseg l hl, hB l, hQ0] at h1
    linarith
  have h1 : B - (1 / 2) * N = 0 := by
    have hA := hle 1 ⟨by norm_num, le_rfl⟩
    have h2 := hmax₁ h₀S
    simp only [mem_ofPred_eq] at h2
    have e1 := hseg 1 ⟨by norm_num, le_rfl⟩
    have e2 : (1 - (1:ℝ)) • (a₀, b₀, p₀, r₀) + (1:ℝ) • (a₁, b₁, p₁, r₁) = (a₁, b₁, p₁, r₁) := by
      simp
    rw [e2, hB 1] at e1
    linarith
  have hhalf := hle (1 / 2) ⟨by norm_num, by norm_num⟩
  refine cor963_diff_of_le hφ0 hφχ hχθ hθ ha₀ hb₀ hp₀ hr₀ ha₁ hb₁ hp₁ hr₁ e₀ e₁ ?_
  nlinarith

/-- **Corollary 9.6.3**, "in particular" (caps): if the data of two maximizers on a convex class
are the support data `a = h_K ∘ α`, `b = h_K ∘ β` of two θ-caps (`Acute.IsCapθ θ θ`, any
`0 < θ < π`) together with Lipschitz tail data, the caps differ by a horizontal translation:
`K₁ = K₀ + (v, 0)`. -/
theorem cor963_caps (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    {S : Set Cor963Data} (hS : Convex ℝ S) {K₀ K₁ : Set ℝ²} (hK₀ : IsCapθ θ θ K₀)
    (hK₁ : IsCapθ θ θ K₁)
    (hp₀ : LipschitzWith Lp₀ p₀) (hr₀ : LipschitzWith Lr₀ r₀) (hp₁ : LipschitzWith Lp₁ p₁)
    (hr₁ : LipschitzWith Lr₁ r₁)
    (e₀ : Cor963End θ φ χ (suppA θ K₀) (suppB K₀) p₀ r₀)
    (e₁ : Cor963End θ φ χ (suppA θ K₁) (suppB K₁) p₁ r₁)
    (h₀S : (suppA θ K₀, suppB K₀, p₀, r₀) ∈ S) (h₁S : (suppA θ K₁, suppB K₁, p₁, r₁) ∈ S)
    (hmax₀ : IsMaxOn (cor963Q θ φ χ) S (suppA θ K₀, suppB K₀, p₀, r₀))
    (hmax₁ : IsMaxOn (cor963Q θ φ χ) S (suppA θ K₁, suppB K₁, p₁, r₁)) :
    ∃ v : ℝ, K₁ = (· + !₂[v, 0]) '' K₀ := by
  obtain ⟨La₀, ha₀⟩ := lipschitzWith_suppA hK₀.isCompact hK₀.nonempty θ
  obtain ⟨Lb₀, hb₀⟩ := lipschitzWith_suppB hK₀.isCompact hK₀.nonempty
  obtain ⟨La₁, ha₁⟩ := lipschitzWith_suppA hK₁.isCompact hK₁.nonempty θ
  obtain ⟨Lb₁, hb₁⟩ := lipschitzWith_suppB hK₁.isCompact hK₁.nonempty
  obtain ⟨v, hv, -, -⟩ := cor963_max hφ0 hφχ hχθ hθ hS ha₀ hb₀ hp₀ hr₀ ha₁ hb₁ hp₁ hr₁ e₀ e₁
    h₀S h₁S hmax₀ hmax₁
  refine ⟨v, hK₁.eq_image_add_of_supports hK₀ v (fun t ht => ?_) (fun t ht => ?_)⟩
  · have := (hv t ht).1; linarith
  · have := (hv t ht).2; linarith

end AngledSofa.Paper
