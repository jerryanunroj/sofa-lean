import SofaProof.Obtuse.PatternII.Concavity

/-!
# Lemma 17.7.1 (Closed curves), as printed

**Lemma 17.7.1 (Closed curves).** Let `0 < γ ≤ π/2`. For every `η ∈ W₀^{1,2}([0, γ]; ℝ²)`,
`(3/2) ∫₀^γ η × η' dt + ½ ∫₀^γ |η|² dt ≤ ½ ∫₀^γ [(e₁ · η')² + (e₂ · η')²] dt`.

Here `e₁(t) = (sin(γ − t), cos(γ − t))` and `e₂(t) = (sin t, −cos t)`, as in
`AngledSofa.Obtuse.Concavity.closed_curves`, and `η × η' = η₁ η₂' − η₂ η₁'`.

**Function class.** Following the repository's convention for Section 17.7 (the header of
`Obtuse/PatternII/Concavity.lean` and `docs/PART3_PLAN.md`, §5.3), `η = (η₁, η₂)` ranges over
pairs of functions that are Lipschitz on `[0, γ]` (`LipI γ`) and vanish at `0` and `γ`; `η'` is
`deriv`, which is the a.e. derivative of such a function. These are exactly the curves that occur
in Theorem 17.8.1. The full printed range `0 < γ ≤ π/2` is covered, including the endpoint
`γ = π/2`, and the inequality carries the gap `½ ∫ |η|²`. The existing `closed_curves` gives only
the strict form without the gap, for `γ < π/2`.

## Proof (as printed)

In the frame `m = u_{t − γ/2}`, `n = u_{t − γ/2 + π/2}` write `η = p m + r n`. With
`S = sin²(γ/2)`, `C = cos²(γ/2)`, the difference of the two sides is
`W = ∫ S p'² + C r'² − p r' − (½ + S) p² − (½ + C) r²` (the frame change is copied from the proof
of `closed_curves`). Put `u = (γ/π)² ≤ 1/4`. The Dirichlet inequality gives `‖p‖² ≤ u ‖p'‖²` and
`‖r‖² ≤ u ‖r'‖²`. For the mixed term, `∫ r' = 0`, so `∫ p r' = ∫ (p − c) r'` for every constant
`c`, and the periodic Wirtinger inequality (`periodic_wirtinger`) gives a `c` with
`‖p − c‖² ≤ (u/4) ‖p'‖²`. The pointwise bound `(p − c) r' ≤ 2 (p − c)² + r'²/8` (arithmetic and
geometric means) then gives `∫ p r' ≤ (u/2) ‖p'‖² + ⅛ ‖r'‖²`. With `S ≥ 2u` (the chord bound for
sine) and `C ≥ 1/2`, this leaves `W ≥ ½ (‖p‖² + ‖r‖²) = ½ ‖η‖²` (`gap_algebra`).

`periodic_wirtinger` is derived from the Dirichlet inequality alone. If `p(0) = p(L) = 0`, the
intermediate value theorem gives `a ∈ [0, L/2]` with `p(a) = p(a + L/2) =: c`. Extend `p` to
`[0, 2L]` by `p(s) = p(s − L)` (`perExt`). Then `p − c` vanishes at both ends of the two arcs
`[a, a + L/2]` and `[a + L/2, a + L]`, each of length `L/2`, and the Dirichlet inequality on each
arc gives `π² ∫₀^L (p − c)² ≤ (L/2)² ∫₀^L p'²`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Concavity.L1771

open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped NNReal

/-- Interval integrals over `[a, b]` agree if the integrands agree on `(a, b)`. -/
theorem icongr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, f t = g t) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume b] with t htb ht
  rw [uIoc_of_le hab] at ht
  exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- The extension of `p` from `[0, L]` to `[0, 2L]` by `p(s) = p(s − L)` for `s > L`. -/
def perExt (L : ℝ) (p : ℝ → ℝ) (s : ℝ) : ℝ := if s ≤ L then p s else p (s - L)

/-- If `p` is `K`-Lipschitz on `[0, L]` and `p(0) = p(L) = 0`, then its extension `perExt L p`
is `K`-Lipschitz on `[0, 2L]`. -/
theorem perExt_lip {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K p (Icc 0 L)) (h0 : p 0 = 0) (h1 : p L = 0) :
    LipschitzOnWith K (perExt L p) (Icc 0 (2 * L)) := by
  have key : ∀ x ∈ Icc 0 (2 * L), ∀ y ∈ Icc 0 (2 * L), x ≤ y →
      dist (perExt L p x) (perExt L p y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : x - y ≤ 0)]
    unfold perExt
    by_cases hxL : x ≤ L <;> by_cases hyL : y ≤ L
    · simp only [hxL, hyL, if_true]
      have := hK.dist_le_mul x ⟨hx.1, hxL⟩ y ⟨hy.1, hyL⟩
      rwa [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : x - y ≤ 0)] at this
    · simp only [hxL, hyL, if_true, if_false]
      have a := hK.dist_le_mul x ⟨hx.1, hxL⟩ L ⟨hL, le_rfl⟩
      have b := hK.dist_le_mul 0 ⟨le_rfl, hL⟩ (y - L) ⟨by linarith, by linarith [hy.2]⟩
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : x - L ≤ 0), h1] at a
      rw [Real.dist_eq, Real.dist_eq, h0, zero_sub, zero_sub, abs_neg, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ y - L)] at b
      calc |p x - p (y - L)| ≤ |p x - 0| + |0 - p (y - L)| := abs_sub_le _ _ _
        _ ≤ K * (-(x - L)) + K * (y - L) := by rw [zero_sub, abs_neg]; exact add_le_add a b
        _ = K * (-(x - y)) := by ring
    · exact absurd (hxy.trans hyL) hxL
    · simp only [hxL, hyL, if_false]
      have := hK.dist_le_mul (x - L) ⟨by linarith, by linarith [hx.2]⟩ (y - L)
        ⟨by linarith, by linarith [hy.2]⟩
      rwa [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : x - L - (y - L) ≤ 0),
        show x - L - (y - L) = x - y by ring] at this
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h | h
  · exact key x hx y hy h
  · rw [dist_comm, dist_comm x]; exact key y hy x hx h

/-- **The periodic Wirtinger inequality** used in the proof of Lemma 17.7.1: for `p` Lipschitz on
`[0, L]` with `p(0) = p(L) = 0` there is a constant `c` with
`4π² ∫₀^L (p − c)² ≤ L² ∫₀^L p'²`, that is, `‖p − c‖ ≤ (L/(2π)) ‖p'‖`. (The paper takes `c` to be
the mean of `p`; any constant suffices for the proof.) -/
theorem periodic_wirtinger {L : ℝ} (hL : 0 < L) {p : ℝ → ℝ} (hp : LipI L p) (h0 : p 0 = 0)
    (h1 : p L = 0) :
    ∃ c : ℝ, 4 * π ^ 2 * ∫ t in (0 : ℝ)..L, (p t - c) ^ 2 ≤
      L ^ 2 * ∫ t in (0 : ℝ)..L, deriv p t ^ 2 := by
  have hLp : LipI L p := hp
  obtain ⟨K, hK⟩ := hp
  -- a point `a ∈ [0, L/2]` with `p(a) = p(a + L/2)`
  have hcont : ContinuousOn (fun a => p (a + L / 2) - p a) (uIcc 0 (L / 2)) := by
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.sub ?_ (hK.continuousOn.mono (Icc_subset_Icc le_rfl (by linarith)))
    refine hK.continuousOn.comp (continuous_add_const _).continuousOn fun a ha => ?_
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hmem : (0 : ℝ) ∈ uIcc ((fun a => p (a + L / 2) - p a) 0)
      ((fun a => p (a + L / 2) - p a) (L / 2)) := by
    simp only [zero_add, h0, sub_zero, show L / 2 + L / 2 = L by ring, h1, zero_sub]
    rw [mem_uIcc]
    rcases le_total 0 (p (L / 2)) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨a, ha, hpa⟩ := intermediate_value_uIcc hcont hmem
  rw [uIcc_of_le (by linarith)] at ha
  simp only at hpa
  refine ⟨p a, ?_⟩
  set c := p a with hc
  set P := perExt L p with hPdef
  have hPl := perExt_lip hL.le hK h0 h1
  have hP2 : LipI (2 * L) P := ⟨K, hPl⟩
  have hPle : ∀ s, s ≤ L → P s = p s := fun s hs => if_pos hs
  have hPge : ∀ s, L ≤ s → P s = p (s - L) := by
    intro s hs
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h, hPle L le_rfl, sub_self, h0, h1]
    · exact if_neg (not_le.2 h)
  have hdlt : ∀ s, s < L → deriv P s = deriv p s := fun s hs => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact hPle x (le_of_lt hx)
  have hdgt : ∀ s, L < s → deriv P s = deriv p (s - L) := fun s hs => by
    rw [← deriv_comp_sub_const]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hPge x (le_of_lt hx)
  -- the two shifted functions
  have lipq : ∀ b, 0 ≤ b → b + L / 2 ≤ 2 * L → LipI (L / 2) (fun t => P (t + b) - c) := by
    intro b hb0 hb1
    refine LipI.sub ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩ (LipI.const _ c)
    rw [← dist_add_right x y b]
    exact hPl.dist_le_mul _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdq : ∀ b, (fun t => deriv (fun t => P (t + b) - c) t ^ 2) =
      fun t => deriv P (t + b) ^ 2 := by
    intro b; funext t; rw [deriv_sub_const, deriv_comp_add_const]
  have d1 := dirichlet (by linarith) (lipq a ha.1 (by linarith [ha.2]))
    (by simp [hPle a (by linarith [ha.2]), hc]) (by
      show P (L / 2 + a) - c = 0
      rw [hPle _ (by linarith [ha.2]), add_comm, hc]; exact hpa)
  have d2 := dirichlet (by linarith) (lipq (a + L / 2) (by linarith [ha.1]) (by linarith [ha.2]))
    (by
      show P (0 + (a + L / 2)) - c = 0
      rw [zero_add, hPle _ (by linarith [ha.2]), hc]; exact hpa)
    (by
      show P (L / 2 + (a + L / 2)) - c = 0
      rw [hPge _ (by linarith [ha.1]), show L / 2 + (a + L / 2) - L = a by ring, hc, sub_self])
  rw [hdq] at d1 d2
  rw [integral_comp_add_right (fun t => (P t - c) ^ 2),
    integral_comp_add_right (fun t => deriv P t ^ 2)] at d1 d2
  simp only [zero_add] at d1 d2
  rw [show L / 2 + a = a + L / 2 by ring] at d1
  rw [show L / 2 + (a + L / 2) = a + L by ring] at d2
  have iF : IntervalIntegrable (fun t => (P t - c) ^ 2) volume 0 (2 * L) :=
    (((BM.of_lip hP2).sub (BM.const _ c)).pow 2).ii (by linarith)
  have iD : IntervalIntegrable (fun t => deriv P t ^ 2) volume 0 (2 * L) :=
    ((BM.deriv hP2).pow 2).ii (by linarith)
  have sub : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 (2 * L) → ∀ x y, 0 ≤ x → x ≤ y →
      y ≤ 2 * L → IntervalIntegrable f volume x y := by
    intro f hf x y hx hxy hy
    refine hf.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hx hy
  have split : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 (2 * L) →
      (∫ t in a..a + L / 2, f t) + (∫ t in a + L / 2..a + L, f t) =
        (∫ t in a..L, f t) + ∫ t in L..a + L, f t := by
    intro f hf
    rw [integral_add_adjacent_intervals (sub hf _ _ ha.1 (by linarith) (by linarith [ha.2]))
        (sub hf _ _ (by linarith [ha.1]) (by linarith) (by linarith [ha.2])),
      integral_add_adjacent_intervals (sub hf _ _ ha.1 (by linarith [ha.2]) (by linarith))
        (sub hf _ _ (by linarith) (by linarith [ha.1]) (by linarith [ha.2]))]
  have iFp : IntervalIntegrable (fun t => (p t - c) ^ 2) volume 0 L :=
    (((BM.of_lip hLp).sub (BM.const _ c)).pow 2).ii hL.le
  have iDp : IntervalIntegrable (fun t => deriv p t ^ 2) volume 0 L :=
    ((BM.deriv hLp).pow 2).ii hL.le
  have subp : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 L → ∀ x y, 0 ≤ x → x ≤ y →
      y ≤ L → IntervalIntegrable f volume x y := by
    intro f hf x y hx hxy hy
    refine hf.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le hL.le]
    exact Icc_subset_Icc hx hy
  have eF : (∫ t in a..L, (P t - c) ^ 2) + (∫ t in L..a + L, (P t - c) ^ 2) =
      ∫ t in (0 : ℝ)..L, (p t - c) ^ 2 := by
    have e1 : ∫ t in a..L, (P t - c) ^ 2 = ∫ t in a..L, (p t - c) ^ 2 := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [ha.2])] at ht
      simp only [hPle t ht.2]
    have e2 : ∫ t in L..a + L, (P t - c) ^ 2 = ∫ t in L..a + L, (p (t - L) - c) ^ 2 := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [ha.1])] at ht
      simp only [hPge t ht.1]
    rw [e1, e2, integral_comp_sub_right (fun t => (p t - c) ^ 2), sub_self, add_sub_cancel_right,
      add_comm, integral_add_adjacent_intervals (subp iFp _ _ le_rfl ha.1 (by linarith [ha.2]))
        (subp iFp _ _ ha.1 (by linarith [ha.2]) le_rfl)]
  have eD : (∫ t in a..L, deriv P t ^ 2) + (∫ t in L..a + L, deriv P t ^ 2) =
      ∫ t in (0 : ℝ)..L, deriv p t ^ 2 := by
    have e1 : ∫ t in a..L, deriv P t ^ 2 = ∫ t in a..L, deriv p t ^ 2 :=
      icongr_Ioo (by linarith [ha.2]) fun t ht => by rw [hdlt t ht.2]
    have e2 : ∫ t in L..a + L, deriv P t ^ 2 = ∫ t in L..a + L, deriv p (t - L) ^ 2 :=
      icongr_Ioo (by linarith [ha.1]) fun t ht => by rw [hdgt t ht.1]
    rw [e1, e2, integral_comp_sub_right (fun t => deriv p t ^ 2), sub_self, add_sub_cancel_right,
      add_comm, integral_add_adjacent_intervals (subp iDp _ _ le_rfl ha.1 (by linarith [ha.2]))
        (subp iDp _ _ ha.1 (by linarith [ha.2]) le_rfl)]
  have sF := split _ iF
  have sD := split _ iD
  rw [eF] at sF
  rw [eD] at sD
  have hL2 : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
  rw [hL2] at d1 d2
  nlinarith

/-- `(γ/π)² ≤ 1/4` for `0 ≤ γ ≤ π/2`. -/
theorem gamma_div_pi_sq_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) : (γ / π) ^ 2 ≤ 1 / 4 := by
  have hpi := pi_pos
  have h2 : γ / π ≤ 1 / 2 := by rw [div_le_iff₀ hpi]; linarith
  calc (γ / π) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = 1 / 4 := by norm_num

/-- From `π² I ≤ γ² X` to `I ≤ (γ/π)² X`. -/
theorem scale_bound {γ I X : ℝ} (h : π ^ 2 * I ≤ γ ^ 2 * X) : I ≤ (γ / π) ^ 2 * X := by
  have hpi := pi_pos
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- The final estimate in the proof of Lemma 17.7.1. Here `X = ‖p'‖²`, `Y = ‖r'‖²`, `IP = ‖p‖²`,
`IR = ‖r‖²`, `J = ‖p − c‖²`, and `Wi` is the integral `W`; `hW` is the bound for `W` after the
mixed term has been estimated by `2 (p − c)² + r'²/8`. The coefficient bounds
`S(1 − u) − u/2 ≥ u` and `C(1 − u) − u/2 ≥ 1/4` give `W ≥ ½ (‖p‖² + ‖r‖²)`. -/
theorem gap_algebra {S C u X Y IP IR J Wi : ℝ} (hSu : 2 * u ≤ S) (hCu : 1 / 2 ≤ C)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hIP : IP ≤ u * X)
    (hIR : IR ≤ u * Y) (hJ : 4 * J ≤ u * X)
    (hW : S * X + (C - 1 / 8) * Y - (1 / 2 + S) * IP - (1 / 2 + C) * IR - 2 * J ≤ Wi) :
    (1 / 2) * (IP + IR) ≤ Wi := by
  have n1 : 0 ≤ (S - 2 * u) * (1 - u) * X :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hX0
  have n2 : 0 ≤ u * (1 / 2 - 2 * u) * X := mul_nonneg (mul_nonneg hu0 (by linarith)) hX0
  have n3 : 0 ≤ (C - 1 / 2) * (1 - u) * Y :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hY0
  have n4 : 0 ≤ (3 / 8 - 3 / 2 * u) * Y := mul_nonneg (by linarith) hY0
  have m1 := mul_le_mul_of_nonneg_left hIP (by linarith : (0 : ℝ) ≤ 1 + S)
  have m2 := mul_le_mul_of_nonneg_left hIR (by linarith : (0 : ℝ) ≤ 1 + C)
  linarith

/-- **Lemma 17.7.1 (Closed curves)**, as printed, for Lipschitz `η = (η₁, η₂)` vanishing at both
ends of `[0, γ]`, for every `0 < γ ≤ π/2`:
`(3/2) ∫₀^γ η × η' + ½ ∫₀^γ |η|² ≤ ½ ∫₀^γ [(e₁ · η')² + (e₂ · η')²]`, where
`η × η' = η₁ η₂' − η₂ η₁'`, `e₁(t) = (sin(γ − t), cos(γ − t))` and `e₂(t) = (sin t, −cos t)`.
The paper's class `W₀^{1,2}` is replaced by Lipschitz curves (see the module docstring). -/
theorem lemma1771 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ π / 2) {η1 η2 : ℝ → ℝ}
    (h1 : LipI γ η1) (h2 : LipI γ η2) (a1 : η1 0 = 0) (a2 : η2 0 = 0) (b1 : η1 γ = 0)
    (b2 : η2 γ = 0) :
    (3 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) +
        (1 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t ^ 2 + η2 t ^ 2)) ≤
      (1 / 2) * (∫ t in (0 : ℝ)..γ, ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
          (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) := by
  have hγ := hγ0.le
  have hpi := pi_pos
  set P : ℝ → ℝ := fun t => η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2) with hPdef
  set R : ℝ → ℝ := fun t => -(η1 t * sin (t - γ / 2)) + η2 t * cos (t - γ / 2) with hRdef
  have lc : LipI γ (fun t => cos (t - γ / 2)) := LipI.of_contDiff (by fun_prop)
  have ls : LipI γ (fun t => sin (t - γ / 2)) := LipI.of_contDiff (by fun_prop)
  have hP : LipI γ P := (h1.mul lc).add (h2.mul ls)
  have hR : LipI γ R := (h1.mul ls).neg.add (h2.mul lc)
  have hP0 : P 0 = 0 := by simp [hPdef, a1, a2]
  have hR0 : R 0 = 0 := by simp [hRdef, a1, a2]
  have hPγ : P γ = 0 := by simp [hPdef, b1, b2]
  have hRγ : R γ = 0 := by simp [hRdef, b1, b2]
  have hψ : ∀ t, HasDerivAt (fun t => t - γ / 2) 1 t := fun t => (hasDerivAt_id t).sub_const _
  -- derivatives of `p` and `r` where `η` is differentiable
  have hdP : ∀ t, DifferentiableAt ℝ η1 t → DifferentiableAt ℝ η2 t →
      HasDerivAt P ((deriv η1 t * cos (t - γ / 2) + deriv η2 t * sin (t - γ / 2)) + R t) t := by
    intro t d1 d2
    have h := (d1.hasDerivAt.mul ((hψ t).cos)).add (d2.hasDerivAt.mul ((hψ t).sin))
    refine h.congr_deriv ?_
    simp only [hRdef]; ring
  have hdR : ∀ t, DifferentiableAt ℝ η1 t → DifferentiableAt ℝ η2 t →
      HasDerivAt R ((-(deriv η1 t * sin (t - γ / 2)) + deriv η2 t * cos (t - γ / 2)) - P t) t := by
    intro t d1 d2
    have h := (d1.hasDerivAt.mul ((hψ t).sin)).neg.add (d2.hasDerivAt.mul ((hψ t).cos))
    refine h.congr_deriv ?_
    simp only [hPdef]; ring
  set S := sin (γ / 2) ^ 2 with hS
  set C := cos (γ / 2) ^ 2 with hC
  have hSC : S + C = 1 := sin_sq_add_cos_sq _
  set k := 2 * S - 3 / 2 with hk
  -- the integrand in the moving frame
  set F : ℝ → ℝ := fun t => (3 / 2) * (η1 t * deriv η2 t - η2 t * deriv η1 t) -
    (1 / 2) * ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2) with hF
  set W : ℝ → ℝ := fun t => S * deriv P t ^ 2 + C * deriv R t ^ 2 - (1 / 2 + S) * P t ^ 2 -
    (1 / 2 + C) * R t ^ 2 - P t * deriv R t with hW
  set D : ℝ → ℝ := fun t => deriv P t * R t + P t * deriv R t with hD
  have hFW : ∀ᵐ t, t ∈ Ioo 0 γ → F t = -W t + k * D t := by
    filter_upwards [h1.ae_diff hγ, h2.ae_diff hγ] with t d1 d2 ht
    have eP := (hdP t (d1 ht) (d2 ht)).deriv
    have eR := (hdR t (d1 ht) (d2 ht)).deriv
    simp only [hF, hW, hD, eP, eR, hk]
    have e1 : sin (γ - t) = sin (γ / 2) * cos (t - γ / 2) - cos (γ / 2) * sin (t - γ / 2) := by
      rw [show γ - t = γ / 2 - (t - γ / 2) by ring, sin_sub]
    have e2 : cos (γ - t) = cos (γ / 2) * cos (t - γ / 2) + sin (γ / 2) * sin (t - γ / 2) := by
      rw [show γ - t = γ / 2 - (t - γ / 2) by ring, cos_sub]
    have e3 : sin t = sin (t - γ / 2) * cos (γ / 2) + cos (t - γ / 2) * sin (γ / 2) := by
      rw [← sin_add]; ring_nf
    have e4 : cos t = cos (t - γ / 2) * cos (γ / 2) - sin (t - γ / 2) * sin (γ / 2) := by
      rw [← cos_add]; ring_nf
    rw [e1, e2, e3, e4]
    simp only [hPdef, hRdef, hS, hC]
    have py := sin_sq_add_cos_sq (t - γ / 2)
    have pg := sin_sq_add_cos_sq (γ / 2)
    linear_combination (-(3 / 2) * (η1 t * deriv η2 t - η2 t * deriv η1 t)) * py +
      ((η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2)) ^ 2 -
        (-(η1 t * sin (t - γ / 2)) + η2 t * cos (t - γ / 2)) ^ 2 -
        2 * (η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2)) *
          (-(deriv η1 t * sin (t - γ / 2)) + deriv η2 t * cos (t - γ / 2))) * pg
  -- integrability
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM γ f := fun f hf => BM.of_continuous hf
  have bA : BM γ fun t => η1 t * deriv η2 t - η2 t * deriv η1 t :=
    ((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))
  have bK : BM γ fun t => (deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2 :=
    ((((BM.deriv h1).mul (bc _ (by fun_prop))).add
      ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2).add
      ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2)
  have bP := BM.of_lip hP
  have bR := BM.of_lip hR
  have bP' := BM.deriv hP
  have bR' := BM.deriv hR
  have bW : BM γ W :=
    (((((bP'.pow 2).const_mul S).add ((bR'.pow 2).const_mul C)).sub
      ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).sub (bP.mul bR')
  have bD : BM γ D := (bP'.mul bR).add (bP.mul bR')
  have eF : (3 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) -
      (1 / 2) * (∫ t in (0 : ℝ)..γ, ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
        (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) = ∫ t in (0 : ℝ)..γ, F t := by
    rw [hF, intervalIntegral.integral_sub ((bA.ii hγ).const_mul _) ((bK.ii hγ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hD0 : ∫ t in (0 : ℝ)..γ, D t = 0 := by
    have hd : ∀ᵐ t, t ∈ Ioo 0 γ → HasDerivAt (fun t => P t * R t) (D t) t := by
      filter_upwards [h1.ae_diff hγ, h2.ae_diff hγ] with t d1 d2 ht
      have eP := hdP t (d1 ht) (d2 ht)
      have eR := hdR t (d1 ht) (d2 ht)
      have := eP.mul eR
      rwa [← eP.deriv, ← eR.deriv] at this
    rw [ftc hγ (hP.mul hR) hd]
    simp [hP0, hRγ]
  have eFW : ∫ t in (0 : ℝ)..γ, F t = -(∫ t in (0 : ℝ)..γ, W t) := by
    rw [integral_congr_ioo hγ hFW, intervalIntegral.integral_add (f := fun t => -W t)
      (g := fun t => k * D t) (bW.ii hγ).neg ((bD.ii hγ).const_mul _),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      hD0, mul_zero, add_zero]
  -- the periodic bound for the mixed term
  obtain ⟨c, hc⟩ := periodic_wirtinger hγ0 hP hP0 hPγ
  set X := ∫ t in (0 : ℝ)..γ, deriv P t ^ 2 with hX
  set Y := ∫ t in (0 : ℝ)..γ, deriv R t ^ 2 with hY
  set IP := ∫ t in (0 : ℝ)..γ, P t ^ 2 with hIP
  set IR := ∫ t in (0 : ℝ)..γ, R t ^ 2 with hIR
  set J := ∫ t in (0 : ℝ)..γ, (P t - c) ^ 2 with hJ
  have bPc : BM γ fun t => (P t - c) ^ 2 := (bP.sub (BM.const γ c)).pow 2
  have hR'0 : ∫ t in (0 : ℝ)..γ, deriv R t = 0 := by
    have hd : ∀ᵐ t, t ∈ Ioo 0 γ → HasDerivAt R (deriv R t) t := by
      filter_upwards [hR.ae_diff hγ] with t ht ht'
      exact (ht ht').hasDerivAt
    rw [ftc hγ hR hd, hRγ, hR0, sub_zero]
  have hWlow : S * X + (C - 1 / 8) * Y - (1 / 2 + S) * IP - (1 / 2 + C) * IR - 2 * J ≤
      ∫ t in (0 : ℝ)..γ, W t := by
    have e : S * X + (C - 1 / 8) * Y - (1 / 2 + S) * IP - (1 / 2 + C) * IR - 2 * J =
        ∫ t in (0 : ℝ)..γ, (S * deriv P t ^ 2 + (C - 1 / 8) * deriv R t ^ 2 -
          (1 / 2 + S) * P t ^ 2 - (1 / 2 + C) * R t ^ 2 - 2 * (P t - c) ^ 2 -
          c * deriv R t) := by
      rw [intervalIntegral.integral_sub _ ((bR'.const_mul _).ii hγ),
        intervalIntegral.integral_sub _ ((bPc.const_mul _).ii hγ),
        intervalIntegral.integral_sub _ (((bR.pow 2).const_mul _).ii hγ),
        intervalIntegral.integral_sub _ (((bP.pow 2).const_mul _).ii hγ),
        intervalIntegral.integral_add (((bP'.pow 2).const_mul _).ii hγ)
          (((bR'.pow 2).const_mul _).ii hγ)]
      · simp only [intervalIntegral.integral_const_mul, hX, hY, hIP, hIR, hJ, hR'0, mul_zero,
          sub_zero]
      · exact (((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).ii hγ
      · exact ((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).ii hγ
      · exact (((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).ii hγ
      · exact ((((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).sub (bPc.const_mul _)).ii hγ
    rw [e]
    refine intervalIntegral.integral_mono_on hγ ?_ (bW.ii hγ) fun t _ => ?_
    · exact ((((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).sub (bPc.const_mul _)).sub
          (bR'.const_mul _) |>.ii hγ
    · simp only [hW]
      nlinarith [sq_nonneg (P t - c - deriv R t / 4)]
  -- the norm of `η` in the moving frame
  have hη : ∫ t in (0 : ℝ)..γ, (η1 t ^ 2 + η2 t ^ 2) = IP + IR := by
    rw [hIP, hIR, ← intervalIntegral.integral_add ((bP.pow 2).ii hγ) ((bR.pow 2).ii hγ)]
    refine integral_congr fun t _ => ?_
    simp only [hPdef, hRdef]
    linear_combination (-(η1 t ^ 2 + η2 t ^ 2)) * sin_sq_add_cos_sq (t - γ / 2)
  -- the Dirichlet inequality, the periodic bound and the constants
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hγ fun t _ => sq_nonneg _
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hγ fun t _ => sq_nonneg _
  have key := gap_algebra (sin_sq_half_ge hγ hγ1) (cos_sq_half_ge hγ hγ1) (sq_nonneg _)
    (gamma_div_pi_sq_le hγ hγ1) hX0 hY0
    (scale_bound (dirichlet hγ0 hP hP0 hPγ)) (scale_bound (dirichlet hγ0 hR hR0 hRγ))
    (scale_bound (by linarith [hc] : π ^ 2 * (4 * J) ≤ γ ^ 2 * X)) hWlow
  rw [hη]
  linarith [eF, eFW]

end AngledSofa.Obtuse.Concavity.L1771
