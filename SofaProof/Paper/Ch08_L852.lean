import Mathlib

/-!
# Lemma 8.5.2: clearance between two contacts

**Lemma 8.5.2 (Clearance between two contacts).** Let `0 < b − a < π`, `H ∈ C²([a, b])`,
`H(a) = H(b) = 0` and `H'' + H = f` with `f` continuous and strictly decreasing. If
`H'(a) ≥ 0`, then `H > 0` on `(a, b)` and `H'(b) < 0`. If `H'(a) = 0`, then `f(a) > 0 > f(b)`
and, for `b − a ≤ π/2`, `0 < −H'(b) ≤ −f(b) sin(b − a)`.

## Formalization

`H ∈ C²([a, b])` with `H'' + H = f` is encoded by two functions `H, H'` with
`HasDerivWithinAt H (H' x) [a, b] x` and `HasDerivWithinAt H' (f x − H x) [a, b] x` at every
`x ∈ [a, b]` (one-sided at the ends). The second derivative `f − H` is then continuous on
`[a, b]` because `f` is, so this is exactly a `C²` function on the closed interval satisfying
`H'' + H = f`; `H'(a)` and `H'(b)` are the one-sided derivatives at the ends. The function `f` is
continuous and strictly decreasing on `[a, b]`; nothing is assumed outside `[a, b]`.

## Proof (as printed)

Divide by the solution `sin(t − a)` of the homogeneous equation that vanishes at the first
contact: `(H/sin(t − a))' = N/sin²(t − a)` with `N(t) = H' sin(t − a) − H cos(t − a)`,
`N(a) = 0` and `N' = f sin(t − a)`. Since `f` decreases strictly, `N` can change sign only from
positive to negative (`Lemma852Hyp.N_neg`). The quotient starts at `H'(a) ≥ 0` (its limit at `a⁺`)
and ends at zero, so it is strictly positive in between, with `N(b) < 0`, i.e. `H'(b) < 0`.

When `H'(a) = 0`, the identity `H(b) = ∫ₐᵇ f(x) sin(b − x) dx = 0` forces both signs of `f`; we
use its differential form `P(t) = H'(t) sin(b − t) + H(t) cos(b − t)`, `P' = f sin(b − t)`,
`P(a) = P(b) = 0`. For the bound, `H'(b) = ∫ₐᵇ f(x) cos(b − x) dx` and `cos(b − x) ≥ 0`; we use
`M(t) = H'(t) cos(b − t) − H(t) sin(b − t) + f(b) sin(b − t)`, `M' = (f − f(b)) cos(b − t) ≥ 0`.

## Main statements

* `Paper.Lemma852Hyp.H_pos`, `Paper.Lemma852Hyp.deriv_neg`: the case `H'(a) ≥ 0`.
* `Paper.Lemma852Hyp.signs`, `Paper.Lemma852Hyp.bound`: the case `H'(a) = 0`.
* `Paper.lemma852`: the whole printed statement.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology

/-- Strict monotonicity on `[c, d]` from a positive derivative on `(c, d)`. -/
theorem lemma852_strictMonoOn {φ φ' : ℝ → ℝ} {c d : ℝ} (hc : ContinuousOn φ (Icc c d))
    (hd : ∀ x ∈ Ioo c d, HasDerivAt φ (φ' x) x) (hp : ∀ x ∈ Ioo c d, 0 < φ' x) :
    StrictMonoOn φ (Icc c d) :=
  strictMonoOn_of_deriv_pos (convex_Icc c d) hc fun x hx => by
    rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hp x hx

/-- Strict antitonicity on `[c, d]` from a negative derivative on `(c, d)`. -/
theorem lemma852_strictAntiOn {φ φ' : ℝ → ℝ} {c d : ℝ} (hc : ContinuousOn φ (Icc c d))
    (hd : ∀ x ∈ Ioo c d, HasDerivAt φ (φ' x) x) (hp : ∀ x ∈ Ioo c d, φ' x < 0) :
    StrictAntiOn φ (Icc c d) :=
  strictAntiOn_of_deriv_neg (convex_Icc c d) hc fun x hx => by
    rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hp x hx

/-- Monotonicity on `[c, d]` from a nonnegative derivative on `(c, d)`. -/
theorem lemma852_monotoneOn {φ φ' : ℝ → ℝ} {c d : ℝ} (hc : ContinuousOn φ (Icc c d))
    (hd : ∀ x ∈ Ioo c d, HasDerivAt φ (φ' x) x) (hp : ∀ x ∈ Ioo c d, 0 ≤ φ' x) :
    MonotoneOn φ (Icc c d) :=
  monotoneOn_of_deriv_nonneg (convex_Icc c d) hc
    (fun x hx => by rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hp x hx

section

variable {a b : ℝ} {H H' f : ℝ → ℝ}

/-- The standing hypotheses of Lemma 8.5.2 (as a structure, to share them between the parts). -/
structure Lemma852Hyp (a b : ℝ) (H H' f : ℝ → ℝ) : Prop where
  pos : 0 < b - a
  lt_pi : b - a < π
  dH : ∀ x ∈ Icc a b, HasDerivWithinAt H (H' x) (Icc a b) x
  dH' : ∀ x ∈ Icc a b, HasDerivWithinAt H' (f x - H x) (Icc a b) x
  cont : ContinuousOn f (Icc a b)
  anti : StrictAntiOn f (Icc a b)
  ha : H a = 0
  hb : H b = 0

namespace Lemma852Hyp

variable (S : Lemma852Hyp a b H H' f)
include S

theorem hab : a < b := by linarith [S.pos]

theorem contH : ContinuousOn H (Icc a b) := fun x hx => (S.dH x hx).continuousWithinAt

theorem contH' : ContinuousOn H' (Icc a b) := fun x hx => (S.dH' x hx).continuousWithinAt

theorem derivH {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt H (H' x) x :=
  (S.dH x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem derivH' {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt H' (f x - H x) x :=
  (S.dH' x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem sin_pos_left {t : ℝ} (ht : t ∈ Ioc a b) : 0 < sin (t - a) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, S.lt_pi])

theorem sin_pos_right {t : ℝ} (ht : t ∈ Ico a b) : 0 < sin (b - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, S.lt_pi])

/-- `N(t) = H'(t) sin(t − a) − H(t) cos(t − a)`. -/
def N (H H' : ℝ → ℝ) (a t : ℝ) : ℝ := H' t * sin (t - a) - H t * cos (t - a)

theorem N_a : N H H' a a = 0 := by simp [N, S.ha]

theorem contN : ContinuousOn (N H H' a) (Icc a b) :=
  (S.contH'.mul (by fun_prop)).sub (S.contH.mul (by fun_prop))

theorem derivN {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (N H H' a) (f x * sin (x - a)) x := by
  have hs : HasDerivAt (fun t => sin (t - a)) (cos (x - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).sin
  have hc : HasDerivAt (fun t => cos (t - a)) (-sin (x - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).cos
  refine ((S.derivH' hx).mul hs |>.sub ((S.derivH hx).mul hc)).congr_deriv ?_
  ring

/-- `N` can change sign only from positive to negative: if `N(t₀) ≤ 0` at some `t₀ ∈ (a, b]`, then
`f(t₀) < 0` and `N < 0` on `(t₀, b]`. -/
theorem N_neg {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc a b) (hN : N H H' a t₀ ≤ 0) :
    f t₀ < 0 ∧ ∀ t ∈ Ioc t₀ b, N H H' a t < 0 := by
  have hf0 : f t₀ < 0 := by
    by_contra hcon
    push Not at hcon
    have hm : StrictMonoOn (N H H' a) (Icc a t₀) :=
      lemma852_strictMonoOn (S.contN.mono (Icc_subset_Icc le_rfl ht₀.2))
        (fun x hx => S.derivN ⟨hx.1, hx.2.trans_le ht₀.2⟩) fun x hx => by
          have hfx : f t₀ < f x := S.anti ⟨hx.1.le, hx.2.le.trans ht₀.2⟩
            ⟨ht₀.1.le, ht₀.2⟩ hx.2
          exact mul_pos (by linarith) (S.sin_pos_left ⟨hx.1, (hx.2.trans_le ht₀.2).le⟩)
    have := hm ⟨le_rfl, ht₀.1.le⟩ ⟨ht₀.1.le, le_rfl⟩ ht₀.1
    rw [S.N_a] at this
    linarith
  refine ⟨hf0, fun t ht => ?_⟩
  have ha : StrictAntiOn (N H H' a) (Icc t₀ b) :=
    lemma852_strictAntiOn (S.contN.mono (Icc_subset_Icc ht₀.1.le le_rfl))
      (fun x hx => S.derivN ⟨ht₀.1.trans hx.1, hx.2⟩) fun x hx => by
        have hfx : f x < f t₀ := S.anti ⟨ht₀.1.le, ht₀.2⟩
          ⟨(ht₀.1.trans hx.1).le, hx.2.le⟩ hx.1
        exact mul_neg_of_neg_of_pos (by linarith)
          (S.sin_pos_left ⟨ht₀.1.trans hx.1, hx.2.le⟩)
  have := ha ⟨le_rfl, ht₀.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  linarith

/-- The quotient `Q = H/sin(t − a)`. -/
def Q (H : ℝ → ℝ) (a t : ℝ) : ℝ := H t / sin (t - a)

theorem derivQ {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (Q H a) (N H H' a x / sin (x - a) ^ 2) x := by
  have hs : HasDerivAt (fun t => sin (t - a)) (cos (x - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).sin
  have hne := (S.sin_pos_left (Ioo_subset_Ioc_self hx)).ne'
  refine ((S.derivH hx).div hs hne).congr_deriv ?_
  simp only [N]

theorem contQ {c : ℝ} (hc : a < c) : ContinuousOn (Q H a) (Icc c b) :=
  (S.contH.mono (Icc_subset_Icc hc.le le_rfl)).div (by fun_prop) fun x hx =>
    (S.sin_pos_left ⟨hc.trans_le hx.1, hx.2⟩).ne'

/-- The quotient starts at `H'(a)`: `H(t)/sin(t − a) → H'(a)` as `t → a⁺`. -/
theorem tendsto_Q : Tendsto (Q H a) (𝓝[>] a) (𝓝 (H' a)) := by
  have h1 : HasDerivWithinAt H (H' a) (Ioi a) a :=
    (S.dH a (left_mem_Icc.2 S.hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT S.hab)
  have h2 : HasDerivWithinAt (fun t => sin (t - a)) 1 (Ioi a) a := by
    have := ((hasDerivAt_id a).sub_const a).sin
    simp only [id, sub_self, cos_zero, mul_one] at this
    exact this.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Ioi a)] at h1 h2
  have h3 := h1.mul (h2.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h3
  refine h3.congr' (eventually_nhdsWithin_of_forall fun t (ht : a < t) => ?_)
  have hne : t - a ≠ 0 := sub_ne_zero.2 ht.ne'
  simp only [slope_def_field, Q, S.ha, sub_zero, sub_self, sin_zero]
  by_cases hs : sin (t - a) = 0
  · simp [hs]
  · field_simp

/-- If `N > 0` on `(a, t₁)`, then the quotient at `t₁` exceeds its initial value `H'(a)`. -/
theorem lt_Q_of_N_pos {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc a b) (hN : ∀ x ∈ Ioo a t₁, 0 < N H H' a x) :
    H' a < Q H a t₁ := by
  set t₂ := (a + t₁) / 2
  have h₂ : a < t₂ := by simp only [t₂]; linarith [ht₁.1]
  have h₂' : t₂ < t₁ := by simp only [t₂]; linarith [ht₁.1]
  have hmono : ∀ c ∈ Ioo a t₁, StrictMonoOn (Q H a) (Icc c t₁) := fun c hc =>
    lemma852_strictMonoOn (S.contQ hc.1 |>.mono (Icc_subset_Icc le_rfl ht₁.2))
      (fun x hx => S.derivQ ⟨hc.1.trans hx.1, hx.2.trans_le ht₁.2⟩) fun x hx =>
        div_pos (hN x ⟨hc.1.trans hx.1, hx.2⟩)
          (pow_pos (S.sin_pos_left ⟨hc.1.trans hx.1, (hx.2.trans_le ht₁.2).le⟩) 2)
  have hle : H' a ≤ Q H a t₂ := by
    refine le_of_tendsto S.tendsto_Q ?_
    filter_upwards [Ioo_mem_nhdsGT h₂] with t ht
    exact (hmono t ⟨ht.1, ht.2.trans h₂'⟩ ⟨le_rfl, (ht.2.trans h₂').le⟩
      ⟨ht.2.le, h₂'.le⟩ ht.2).le
  have := hmono t₂ ⟨h₂, h₂'⟩ ⟨le_rfl, h₂'.le⟩ ⟨h₂'.le, le_rfl⟩ h₂'
  linarith

theorem Q_b : Q H a b = 0 := by simp [Q, S.hb]

/-- **Lemma 8.5.2**, first part: if `H'(a) ≥ 0`, then `H > 0` on `(a, b)`. -/
theorem H_pos (h0 : 0 ≤ H' a) : ∀ t ∈ Ioo a b, 0 < H t := by
  intro t₁ ht₁
  have hs := S.sin_pos_left (Ioo_subset_Ioc_self ht₁)
  suffices 0 < Q H a t₁ by
    have e : H t₁ = Q H a t₁ * sin (t₁ - a) := by simp only [Q]; field_simp
    rw [e]; exact mul_pos this hs
  by_contra hQ
  push Not at hQ
  by_cases hN : ∀ x ∈ Ioo a t₁, 0 < N H H' a x
  · have := S.lt_Q_of_N_pos (Ioo_subset_Ioc_self ht₁) hN
    linarith
  · push Not at hN
    obtain ⟨t₀, ht₀, hN0⟩ := hN
    have hneg := (S.N_neg ⟨ht₀.1, (ht₀.2.trans ht₁.2).le⟩ hN0).2
    have ha : StrictAntiOn (Q H a) (Icc t₁ b) :=
      lemma852_strictAntiOn (S.contQ ht₁.1) (fun x hx => S.derivQ ⟨ht₁.1.trans hx.1, hx.2⟩)
        fun x hx => div_neg_of_neg_of_pos (hneg x ⟨ht₀.2.trans hx.1, hx.2.le⟩)
          (pow_pos (S.sin_pos_left ⟨ht₁.1.trans hx.1, hx.2.le⟩) 2)
    have := ha ⟨le_rfl, ht₁.2.le⟩ ⟨ht₁.2.le, le_rfl⟩ ht₁.2
    rw [S.Q_b] at this
    linarith

/-- **Lemma 8.5.2**, first part: if `H'(a) ≥ 0`, then `H'(b) < 0`. -/
theorem deriv_neg (h0 : 0 ≤ H' a) : H' b < 0 := by
  have hs := S.sin_pos_left (right_mem_Ioc.2 S.hab)
  have e : N H H' a b = H' b * sin (b - a) := by simp [N, S.hb]
  suffices N H H' a b < 0 by
    rw [e] at this
    exact neg_of_mul_neg_left this hs.le
  by_contra hNb
  push Not at hNb
  by_cases hN : ∀ x ∈ Ioo a b, 0 < N H H' a x
  · have := S.lt_Q_of_N_pos (right_mem_Ioc.2 S.hab) hN
    rw [S.Q_b] at this
    linarith
  · push Not at hN
    obtain ⟨t₀, ht₀, hN0⟩ := hN
    have := (S.N_neg (Ioo_subset_Ioc_self ht₀) hN0).2 b ⟨ht₀.2, le_rfl⟩
    linarith

/-- `P(t) = H'(t) sin(b − t) + H(t) cos(b − t)`. -/
def P (H H' : ℝ → ℝ) (b t : ℝ) : ℝ := H' t * sin (b - t) + H t * cos (b - t)

theorem derivP {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (P H H' b) (f x * sin (b - x)) x := by
  have hs : HasDerivAt (fun t => sin (b - t)) (-cos (b - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub b).sin
  have hc : HasDerivAt (fun t => cos (b - t)) (sin (b - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub b).cos
  refine ((S.derivH' hx).mul hs |>.add ((S.derivH hx).mul hc)).congr_deriv ?_
  ring

theorem contP : ContinuousOn (P H H' b) (Icc a b) :=
  (S.contH'.mul (by fun_prop)).add (S.contH.mul (by fun_prop))

/-- **Lemma 8.5.2**, second part: if `H'(a) = 0`, then `f(a) > 0 > f(b)`. -/
theorem signs (h0 : H' a = 0) : 0 < f a ∧ f b < 0 := by
  have hPa : P H H' b a = 0 := by simp [P, h0, S.ha]
  have hPb : P H H' b b = 0 := by simp [P, S.hb]
  have ha := left_mem_Icc.2 S.hab.le
  have hb := right_mem_Icc.2 S.hab.le
  constructor
  · by_contra hcon
    push Not at hcon
    have := lemma852_strictAntiOn S.contP (fun x hx => S.derivP hx) (fun x hx =>
      mul_neg_of_neg_of_pos (by linarith [S.anti ha (Ioo_subset_Icc_self hx) hx.1])
        (S.sin_pos_right (Ioo_subset_Ico_self hx))) ha hb S.hab
    linarith
  · by_contra hcon
    push Not at hcon
    have := lemma852_strictMonoOn S.contP (fun x hx => S.derivP hx) (fun x hx =>
      mul_pos (by linarith [S.anti (Ioo_subset_Icc_self hx) hb hx.2])
        (S.sin_pos_right (Ioo_subset_Ico_self hx))) ha hb S.hab
    linarith

/-- `M(t) = H'(t) cos(b − t) − H(t) sin(b − t) + f(b) sin(b − t)`. -/
def M (H H' f : ℝ → ℝ) (b t : ℝ) : ℝ := H' t * cos (b - t) - H t * sin (b - t) + f b * sin (b - t)

theorem derivM {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (M H H' f b) ((f x - f b) * cos (b - x)) x := by
  have hs : HasDerivAt (fun t => sin (b - t)) (-cos (b - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub b).sin
  have hc : HasDerivAt (fun t => cos (b - t)) (sin (b - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub b).cos
  refine ((S.derivH' hx).mul hc |>.sub ((S.derivH hx).mul hs) |>.add
    (hs.const_mul (f b))).congr_deriv ?_
  ring

theorem contM : ContinuousOn (M H H' f b) (Icc a b) :=
  ((S.contH'.mul (by fun_prop)).sub (S.contH.mul (by fun_prop))).add (by fun_prop)

/-- **Lemma 8.5.2**, second part: if `H'(a) = 0` and `b − a ≤ π/2`, then
`0 < −H'(b) ≤ −f(b) sin(b − a)`. -/
theorem bound (h0 : H' a = 0) (hπ2 : b - a ≤ π / 2) :
    0 < -H' b ∧ -H' b ≤ -f b * sin (b - a) := by
  refine ⟨by linarith [S.deriv_neg h0.ge], ?_⟩
  have ha := left_mem_Icc.2 S.hab.le
  have hb := right_mem_Icc.2 S.hab.le
  have hm := lemma852_monotoneOn S.contM (fun x hx => S.derivM hx) fun x hx =>
    mul_nonneg (by linarith [S.anti (Ioo_subset_Icc_self hx) hb hx.2])
      (cos_nonneg_of_mem_Icc ⟨by linarith [hx.2, pi_pos], by linarith [hx.1]⟩)
  have := hm ha hb S.hab.le
  simp only [M, h0, S.ha, S.hb, sub_self, sin_zero, cos_zero] at this
  linarith

end Lemma852Hyp

/-- **Lemma 8.5.2** (Clearance between two contacts), as printed. -/
theorem lemma852 (hpos : 0 < b - a) (hπ : b - a < π)
    (hH : ∀ x ∈ Icc a b, HasDerivWithinAt H (H' x) (Icc a b) x)
    (hH' : ∀ x ∈ Icc a b, HasDerivWithinAt H' (f x - H x) (Icc a b) x)
    (hf : ContinuousOn f (Icc a b)) (hfa : StrictAntiOn f (Icc a b))
    (ha : H a = 0) (hb : H b = 0) :
    (0 ≤ H' a → (∀ t ∈ Ioo a b, 0 < H t) ∧ H' b < 0) ∧
    (H' a = 0 → 0 < f a ∧ f b < 0 ∧
      (b - a ≤ π / 2 → 0 < -H' b ∧ -H' b ≤ -f b * sin (b - a))) := by
  have S : Lemma852Hyp a b H H' f := ⟨hpos, hπ, hH, hH', hf, hfa, ha, hb⟩
  exact ⟨fun h0 => ⟨S.H_pos h0, S.deriv_neg h0⟩, fun h0 =>
    ⟨(S.signs h0).1, (S.signs h0).2, S.bound h0⟩⟩

end

end AngledSofa.Paper
