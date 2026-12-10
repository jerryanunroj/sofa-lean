import Mathlib

/-!
# Uniformly Lipschitz families

`ULip s K F` says that `θ ↦ F θ x` is Lipschitz and bounded on `s`, with a constant and a
bound independent of `x ∈ K`. Such families can be differentiated under the integral sign over
`K`. The class is closed under sums, products and primitives in `x`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal Interval

/-- A uniformly Lipschitz and bounded family. -/
def ULip (s K : Set ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∃ M : ℝ, ∀ x ∈ K, LipschitzOnWith C (fun θ => F θ x) s ∧ ∀ θ ∈ s, |F θ x| ≤ M

namespace ULip

variable {s K : Set ℝ} {F G : ℝ → ℝ → ℝ}

theorem lip (h : ULip s K F) : ∃ C : ℝ≥0, ∀ x ∈ K, LipschitzOnWith C (fun θ => F θ x) s :=
  let ⟨C, _, h⟩ := h; ⟨C, fun x hx => (h x hx).1⟩

theorem mono {s' K' : Set ℝ} (h : ULip s K F) (hs : s' ⊆ s) (hK : K' ⊆ K) : ULip s' K' F :=
  let ⟨C, M, h⟩ := h
  ⟨C, M, fun x hx => ⟨(h x (hK hx)).1.mono hs, fun θ hθ => (h x (hK hx)).2 θ (hs hθ)⟩⟩

theorem congr (h : ULip s K F) (he : ∀ θ ∈ s, ∀ x ∈ K, F θ x = G θ x) : ULip s K G := by
  obtain ⟨C, M, h⟩ := h
  refine ⟨C, M, fun x hx => ⟨?_, fun θ hθ => ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [← he a ha x hx, ← he b hb x hx]
    exact (h x hx).1.dist_le_mul a ha b hb
  · rw [← he θ hθ x hx]; exact (h x hx).2 θ hθ

theorem const (c : ℝ) : ULip s K fun _ _ => c :=
  ⟨0, |c|, fun _ _ => ⟨(LipschitzWith.const c).lipschitzOnWith, fun _ _ => le_rfl⟩⟩

/-- A function of `θ` alone. -/
theorem ofFun {g : ℝ → ℝ} {C : ℝ≥0} {M : ℝ} (hg : LipschitzOnWith C g s)
    (hb : ∀ θ ∈ s, |g θ| ≤ M) : ULip s K fun θ _ => g θ :=
  ⟨C, M, fun _ _ => ⟨hg, hb⟩⟩

/-- A function of `x` alone. -/
theorem ofX {k : ℝ → ℝ} {M : ℝ} (hb : ∀ x ∈ K, |k x| ≤ M) : ULip s K fun _ x => k x :=
  ⟨0, M, fun x hx => ⟨(LipschitzWith.const (k x)).lipschitzOnWith, fun _ _ => hb x hx⟩⟩

theorem add (hF : ULip s K F) (hG : ULip s K G) : ULip s K fun θ x => F θ x + G θ x := by
  obtain ⟨C₁, M₁, h₁⟩ := hF
  obtain ⟨C₂, M₂, h₂⟩ := hG
  refine ⟨C₁ + C₂, M₁ + M₂, fun x hx => ⟨?_, fun θ hθ => ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have e1 := (h₁ x hx).1.dist_le_mul a ha b hb
    have e2 := (h₂ x hx).1.dist_le_mul a ha b hb
    rw [Real.dist_eq] at e1 e2 ⊢
    push_cast
    calc |F a x + G a x - (F b x + G b x)| ≤ |F a x - F b x| + |G a x - G b x| := by
          rw [show F a x + G a x - (F b x + G b x) = (F a x - F b x) + (G a x - G b x) by ring]
          exact abs_add_le _ _
      _ ≤ C₁ * dist a b + C₂ * dist a b := add_le_add e1 e2
      _ = (C₁ + C₂) * dist a b := by ring
  · calc |F θ x + G θ x| ≤ |F θ x| + |G θ x| := abs_add_le _ _
      _ ≤ M₁ + M₂ := add_le_add ((h₁ x hx).2 θ hθ) ((h₂ x hx).2 θ hθ)

theorem neg (hF : ULip s K F) : ULip s K fun θ x => -F θ x := by
  obtain ⟨C, M, h⟩ := hF
  refine ⟨C, M, fun x hx => ⟨?_, fun θ hθ => by rw [abs_neg]; exact (h x hx).2 θ hθ⟩⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have := (h x hx).1.dist_le_mul a ha b hb
  rw [Real.dist_eq] at this ⊢
  rw [show -F a x - -F b x = -(F a x - F b x) by ring, abs_neg]
  exact this

theorem sub (hF : ULip s K F) (hG : ULip s K G) : ULip s K fun θ x => F θ x - G θ x := by
  have := hF.add hG.neg
  simpa only [← sub_eq_add_neg] using this

theorem mul (hF : ULip s K F) (hG : ULip s K G) : ULip s K fun θ x => F θ x * G θ x := by
  obtain ⟨C₁, M₁, h₁⟩ := hF
  obtain ⟨C₂, M₂, h₂⟩ := hG
  refine ⟨Real.toNNReal (|M₁| * C₂ + |M₂| * C₁), |M₁| * |M₂|, fun x hx => ⟨?_, fun θ hθ => ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have e1 := (h₁ x hx).1.dist_le_mul a ha b hb
    have e2 := (h₂ x hx).1.dist_le_mul a ha b hb
    have b1 := ((h₁ x hx).2 a ha).trans (le_abs_self M₁)
    have b2 := ((h₂ x hx).2 b hb).trans (le_abs_self M₂)
    simp only [Real.dist_eq] at e1 e2 ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    have hd : 0 ≤ |a - b| := abs_nonneg _
    calc |F a x * G a x - F b x * G b x|
        = |F a x * (G a x - G b x) + G b x * (F a x - F b x)| := by ring_nf
      _ ≤ |F a x| * |G a x - G b x| + |G b x| * |F a x - F b x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |M₁| * (C₂ * |a - b|) + |M₂| * (C₁ * |a - b|) := by
          gcongr
      _ = (|M₁| * C₂ + |M₂| * C₁) * |a - b| := by ring
  · rw [abs_mul]
    exact mul_le_mul (((h₁ x hx).2 θ hθ).trans (le_abs_self _))
      (((h₂ x hx).2 θ hθ).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)

/-- A Lipschitz family on a ball is bounded there if it is bounded at the center. -/
theorem of_lip_ball {θ₀ ε : ℝ} {C : ℝ≥0} {M₀ : ℝ}
    (hL : ∀ x ∈ K, LipschitzOnWith C (fun θ => F θ x) (Metric.ball θ₀ ε))
    (hb : ∀ x ∈ K, |F θ₀ x| ≤ M₀) (hε : 0 < ε) : ULip (Metric.ball θ₀ ε) K F := by
  refine ⟨C, M₀ + C * ε, fun x hx => ⟨hL x hx, fun θ hθ => ?_⟩⟩
  have h := (hL x hx).dist_le_mul θ hθ θ₀ (Metric.mem_ball_self hε)
  rw [Real.dist_eq, Real.dist_eq] at h
  have h2 : |θ - θ₀| < ε := by rwa [Metric.mem_ball, Real.dist_eq] at hθ
  have := abs_sub_abs_le_abs_sub (F θ x) (F θ₀ x)
  have := hb x hx
  nlinarith [C.coe_nonneg]

/-- **Primitives.** If `h` is a uniformly Lipschitz family over `[α, β]` and continuous in `x`,
then `∫_0^t h(θ, x) dx` is a uniformly Lipschitz family over `t ∈ [α, β]` (with `0 ∈ [α, β]`). -/
theorem primitive {h : ℝ → ℝ → ℝ} {α β : ℝ} (hh : ULip s (Icc α β) h)
    (hc : ∀ θ ∈ s, Continuous (h θ)) (h0 : (0 : ℝ) ∈ Icc α β) :
    ULip s (Icc α β) fun θ t => ∫ x in (0 : ℝ)..t, h θ x := by
  obtain ⟨C, M, hL⟩ := hh
  have hR : ∀ t ∈ Icc α β, |t - 0| ≤ β - α := fun t ht => by
    rw [sub_zero, abs_le]; constructor <;> linarith [ht.1, ht.2, h0.1, h0.2]
  have hsub : ∀ t ∈ Icc α β, ∀ x ∈ Ι (0 : ℝ) t, x ∈ Icc α β := fun t ht x hx => by
    rw [uIoc] at hx
    exact ⟨by linarith [hx.1, min_le_left 0 t, le_min h0.1 ht.1],
      by linarith [hx.2, max_le h0.2 ht.2]⟩
  refine ⟨Real.toNNReal ((β - α) * C), (β - α) * |M|, fun t ht => ⟨?_, fun θ hθ => ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq, ← intervalIntegral.integral_sub
      ((hc a ha).intervalIntegrable _ _) ((hc b hb).intervalIntegrable _ _)]
    have hαβ : 0 ≤ β - α := by linarith [ht.1, ht.2]
    rw [Real.coe_toNNReal _ (by positivity)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * |a - b|) (f := fun x => h a x - h b x) (a := 0) (b := t) fun x hx => by
        have := (hL x (hsub t ht x hx)).1.dist_le_mul a ha b hb
        rwa [Real.dist_eq, Real.dist_eq] at this
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc C * |a - b| * |t - 0| ≤ C * |a - b| * (β - α) :=
          mul_le_mul_of_nonneg_left (hR t ht) (by positivity)
      _ = (β - α) * C * |a - b| := by ring
  · have := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := |M|) (f := fun x => h θ x) (a := 0) (b := t) fun x hx =>
        ((hL x (hsub t ht x hx)).2 θ hθ).trans (le_abs_self M)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc |M| * |t - 0| ≤ |M| * (β - α) := mul_le_mul_of_nonneg_left (hR t ht) (abs_nonneg _)
      _ = (β - α) * |M| := by ring

end ULip

/-- **Differentiation under the integral sign for a uniformly Lipschitz family**, with the
derivative given off a countable set. -/
theorem hasDerivAt_integral_ULip {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {a b θ₀ : ℝ} {s S : Set ℝ}
    (hab : a ≤ b) (hs : s ∈ 𝓝 θ₀) (hF : ULip s (Icc a b) F)
    (hc : ∀ θ ∈ s, ContinuousOn (F θ) (Icc a b)) (hS : S.Countable)
    (hd : ∀ t ∈ Icc a b, t ∉ S → HasDerivAt (fun θ => F θ t) (F' t) θ₀) :
    IntervalIntegrable F' volume a b ∧
      HasDerivAt (fun θ => ∫ t in a..b, F θ t) (∫ t in a..b, F' t) θ₀ := by
  obtain ⟨C, hL⟩ := hF.lip
  have hint : ∀ θ ∈ s, IntervalIntegrable (F θ) volume a b := fun θ hθ =>
    (hc θ hθ).intervalIntegrable_of_Icc hab
  have hdae : ∀ᵐ t ∂volume, t ∈ Ι a b → HasDerivAt (fun θ => F θ t) (F' t) θ₀ := by
    filter_upwards [hS.ae_notMem volume] with t htS ht
    rw [uIoc_of_le hab] at ht
    exact hd t (Ioc_subset_Icc_self ht) htS
  -- measurability of `F'` as a limit of difference quotients
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  set θn : ℕ → ℝ := fun n => θ₀ + ε / ((n : ℝ) + 2)
  have hpos : ∀ n : ℕ, 0 < ε / ((n : ℝ) + 2) := fun n => by positivity
  have hθn_mem : ∀ n, θn n ∈ s := fun n => hεs (by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [θn, add_sub_cancel_left]
    rw [abs_of_pos (hpos n), div_lt_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)])
  have hθn_tend : Tendsto θn atTop (𝓝[≠] θ₀) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa [θn] using (tendsto_const_nhds (x := θ₀)).add h2
    · exact Eventually.of_forall fun n => by
        simp only [θn, mem_compl_iff, mem_singleton_iff]
        linarith [hpos n]
  have hmeas : AEStronglyMeasurable F' (volume.restrict (Ι a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => slope (fun θ => F θ t) θ₀ (θn n)) (fun n => ?_) ?_
    · simp only [slope_def_field]
      have h1 := (intervalIntegrable_iff.1 (hint _ (hθn_mem n))).aestronglyMeasurable
      have h2 := (intervalIntegrable_iff.1 (hint _ (mem_of_mem_nhds hs))).aestronglyMeasurable
      exact (continuous_id.div_const _).comp_aestronglyMeasurable (h1.sub h2)
    · rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hdae] with t ht htI
      exact (hasDerivAt_iff_tendsto_slope.1 (ht htI)).comp hθn_tend
  have hlip' : ∀ᵐ t ∂volume, t ∈ Ι a b →
      LipschitzOnWith (Real.nnabs (C : ℝ)) (fun θ => F θ t) s :=
    Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hab] at ht
      simpa using hL t (Ioc_subset_Icc_self ht)
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (C : ℝ))
    hs (Eventually.mono hs fun θ hθ => (intervalIntegrable_iff.1 (hint θ hθ)).aestronglyMeasurable)
    (hint θ₀ (mem_of_mem_nhds hs)) hmeas hlip' intervalIntegrable_const hdae

end AngledSofa.AcuteMono
