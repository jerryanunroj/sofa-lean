import Mathlib

/-!
# The one-dimensional estimates in the proof of Proposition 20.5.2

The proof of Proposition 20.5.2 bounds the slice `λ(y)` of `K ∖ N` at height `y` by
"`2d − λ(y) ≥ (2d − H)⁺ + min{d, (H − J)⁺}`", where `H` is the separation of the two walls
at time `θ/2`, `J` bounds the length of the cap slice and `d` is the width of each arm. It
then integrates the two losses over `0 ≤ y ≤ 1`.

* `volume_le_slice`: the slice estimate, for a set `T` inside `[p, q] ∩ ([L, L + d] ∪
  [R − d, R])` with `L ≤ p`, `q ≤ R`, `q − p ≤ J`: `|T| ≤ min{2d, H} − min{d, (H − J)⁺}`,
  `H = R − L`. This is the printed bound, since `min{2d, H} = 2d − (2d − H)⁺`.
* `integral_le`: the integrated estimate "`∫₀¹ min{d, (v − w − 2wy)⁺} dy ≥ C(v − w − d/2)`"
  and "`∫₀¹ (2d − v + b_θ y)⁺ dy ≥ C(2d − v + b_θ(1 − C/2))`", combined.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.A2052

open Real Set MeasureTheory intervalIntegral
open scoped ENNReal

/-! ## The slice estimate -/

theorem real_case_small {p q L R d J : ℝ} (hp : L ≤ p) (hq : q ≤ R)
    (hJ : q - p ≤ J) (hH : R - L ≤ 2 * d) :
    q - p ≤ min (2 * d) (R - L) - min d (max (R - L - J) 0) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem real_case_large {x y d G : ℝ} (hx : x ≤ d) (hy : y ≤ d)
    {H J : ℝ} (hxy : x + y ≤ 2 * d - H + J) (hH : 2 * d < H)
    (hG : G = min (2 * d) H - min d (max (H - J) 0)) :
    ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal G := by
  have hG' : G = 2 * d - min d (max (H - J) 0) := by rw [hG, min_eq_left hH.le]
  have h1 : d ≤ G := by
    rw [hG']; linarith [min_le_left d (max (H - J) 0)]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
  · rw [ENNReal.ofReal_of_nonpos hx0, ENNReal.ofReal_of_nonpos hy0, zero_add]; positivity
  · rw [ENNReal.ofReal_of_nonpos hx0, zero_add]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_of_nonpos hy0, add_zero]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_add hx0 hy0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hG']
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- **The slice estimate** in the proof of Proposition 20.5.2: "`2d − λ(y) ≥ (2d − H)⁺ +
min{d, (H − J)⁺}`. Indeed when `H ≤ 2d` the available length is at most `min(H, J)`. When
`H > 2d` a slice meeting just one arm loses at least `d`, and a slice meeting both must spend
`H − 2d` of its length on the gap." -/
theorem volume_le_slice {p q L R d J : ℝ} (hp : L ≤ p) (hq : q ≤ R)
    (hJ : q - p ≤ J) {T : Set ℝ} (hT : T ⊆ Icc p q ∩ (Icc L (L + d) ∪ Icc (R - d) R)) :
    volume T ≤ ENNReal.ofReal (min (2 * d) (R - L) - min d (max (R - L - J) 0)) := by
  by_cases hH : R - L ≤ 2 * d
  · calc volume T ≤ volume (Icc p q) := measure_mono (hT.trans inter_subset_left)
      _ = ENNReal.ofReal (q - p) := Real.volume_Icc
      _ ≤ _ := ENNReal.ofReal_le_ofReal (real_case_small hp hq hJ hH)
  · push Not at hH
    have hsub : T ⊆ Icc p (min q (L + d)) ∪ Icc (max p (R - d)) q := by
      intro x hx
      obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hT hx
      · exact Or.inl ⟨h1, le_min h2 h3.2⟩
      · exact Or.inr ⟨max_le h1 h3.1, h2⟩
    calc volume T ≤ volume (Icc p (min q (L + d)) ∪ Icc (max p (R - d)) q) := measure_mono hsub
      _ ≤ volume (Icc p (min q (L + d))) + volume (Icc (max p (R - d)) q) := measure_union_le _ _
      _ = ENNReal.ofReal (min q (L + d) - p) + ENNReal.ofReal (q - max p (R - d)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ ≤ _ := by
          refine real_case_large ?_ ?_ ?_ hH rfl
          · linarith [min_le_right q (L + d)]
          · linarith [le_max_right p (R - d)]
          · linarith [min_le_right q (L + d), le_max_right p (R - d)]

/-! ## The integrated estimate -/

theorem integral_lin (α β a b : ℝ) :
    ∫ y in a..b, (α + β * y) = α * (b - a) + β * (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_add (f := fun _ => α) (g := fun y => β * y)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- **The integrated estimate** in the proof of Proposition 20.5.2. Here `H(y) = v − b y`
(`b = b_θ`) and `H − J = v − w − 2wy` by (20.7). The floor loss satisfies
`∫₀¹ min{d, (v − w − 2wy)⁺} dy ≥ C(v − w − d/2)` since `v ≤ 3w` and `d/(2w) = C`, and on the
ceiling strip of height `C`, `∫₀¹ (2d − H)⁺ ≥ C(2d − v + b(1 − C/2))`. Adding eliminates `v`. -/
theorem integral_le {d w v b C : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hC : 0 ≤ C) (hC1 : C ≤ 1)
    (hwC : 2 * w * C = d) (hv : v ≤ 3 * w) :
    ∫ y in (0 : ℝ)..1, (min (2 * d) (v - b * y) - min d (max (v - w - 2 * w * y) 0)) ≤
      2 * d - C * (3 * d / 2 - w + b * (1 - C / 2)) := by
  set P : ℝ → ℝ := fun y => max (v - w - 2 * w * y) 0 with hP
  set M : ℝ → ℝ := fun y => max (2 * d - (v - b * y)) 0 with hM
  have hPc : Continuous P := by fun_prop
  have hMc : Continuous M := by fun_prop
  have hpt : ∀ y, min (2 * d) (v - b * y) - min d (max (v - w - 2 * w * y) 0) =
      2 * d - M y - (P y - P (y + C)) := by
    intro y
    have e : v - w - 2 * w * (y + C) = v - w - 2 * w * y - d := by linarith
    simp only [hP, hM, e, min_def, max_def]
    split_ifs <;> linarith
  have hII : ∀ (f : ℝ → ℝ), Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun f hf a b => hf.intervalIntegrable a b
  have hPC : Continuous fun y => P (y + C) := hPc.comp (continuous_add_const C)
  rw [intervalIntegral.integral_congr (g := fun y => 2 * d - M y - (P y - P (y + C)))
    (fun y _ => hpt y)]
  rw [intervalIntegral.integral_sub (hII (fun y => 2 * d - M y) (by fun_prop) _ _)
      (hII (fun y => P y - P (y + C)) (hPc.sub hPC) _ _),
    intervalIntegral.integral_sub (hII (fun _ => 2 * d) continuous_const _ _) (hII _ hMc _ _),
    intervalIntegral.integral_sub (hII _ hPc _ _) (hII (fun y => P (y + C)) hPC _ _),
    intervalIntegral.integral_comp_add_right (fun y => P y) C, zero_add,
    integral_interval_sub_interval_comm (hII _ hPc _ _) (hII _ hPc _ _) (hII _ hPc _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  -- the top part of the floor loss vanishes
  have h0 : ∫ y in (1 : ℝ)..(1 + C), P y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    simp only [hP]
    apply max_eq_right
    nlinarith [hy.1]
  -- the floor loss
  have hfl : C * (v - w) - w * C ^ 2 ≤ ∫ y in (0 : ℝ)..C, P y := by
    have := intervalIntegral.integral_mono_on hC
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 C)
      (hII _ hPc _ _) (f := fun y => (v - w) + (-2 * w) * y)
      (fun y _ => by simp only [hP]; exact le_trans (by linarith) (le_max_left _ _))
    rw [integral_lin] at this
    linarith
  -- the ceiling loss
  have hce : C * (2 * d - v) + b * (1 - (1 - C) ^ 2) / 2 ≤ ∫ y in (0 : ℝ)..1, M y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - C) (hII _ hMc _ _)
      (hII _ hMc _ _)]
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..(1 - C), M y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => le_max_right _ _
    have h2 := intervalIntegral.integral_mono_on (show 1 - C ≤ 1 by linarith)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (hII _ hMc _ _) (f := fun y => (2 * d - v) + b * y)
      (fun y _ => by simp only [hM]; exact le_trans (by linarith) (le_max_left _ _))
    rw [integral_lin] at h2
    nlinarith
  rw [h0]
  have : w * C ^ 2 = C * (d / 2) := by rw [← hwC]; ring
  nlinarith

end AngledSofa.Obtuse.PatternI.C2076.A2052
