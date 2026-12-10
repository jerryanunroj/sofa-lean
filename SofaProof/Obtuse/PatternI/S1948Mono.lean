import SofaProof.Obtuse.PatternI.S1948Wedge

/-!
# Theorem 19.4.8: signs of the wall functions

The pointwise facts behind the proof of **Theorem 19.4.8** (defect bound), and behind
Lemmas 19.4.4 (moving a cut) and 19.4.5 (the closing curve).

* `adaptL_mem`, `armF_neg_of_lt_adaptL` and mirrors: the adapted cuts satisfy
  `φ ≤ φ' ≤ m ≤ χ' ≤ χ`, with `F < 0` on `[φ, φ')` and `G < 0` on `(χ', χ]` (Section 19.4).
* `armF_nonneg_of_M`, `armG_nonneg_of_M`: condition (M) of Lemma 19.4.5 forces `F, G ≥ 0` on
  `[a, b]`. This fact is not printed in the paper. It follows by differentiating
  `A_{q(t)}(r)` at `t = r`: the derivative is `q'(r) · u_α(r) = −sF(r)`, and (M) makes the
  function negative to the right of `r`. The mirror argument uses `q'(t) · u_β(t) = sG(t)`.
* `fanA_ne_of_lt`, `fanB_ne_of_lt`: under (M), the upper rays `q(t) + μ v_α(t)` (`μ > 0`)
  of different times are disjoint, and so are the upper rays `q(t) + λ v_β(t)` (`λ < 0`).
  This is also not printed. Indeed `A_{q(t') + μ v_α(t')}(t) = A_{q(t')}(t) − μ sin(t' − t) < 0`
  for `t < t'`, while every point of the ray of time `t` has `A(t) = 0`.
* `D_split`: the affine function `sin b · A_z(a) + sin(θ − a) · B_z(b) = sin(θ − a + b) z₂ + c₀`
  is positive on `D = {A_z(a) > 0, B_z(b) > 0}` and nonpositive on the corner path over
  `[a, b]` (by (M)). Hence `D` lies above the corner path if `θ − a + b < π`, and below it if
  `θ − a + b > π` (the slope of `d` in the proof of Lemma 19.4.5 and Theorem 19.4.8).
* `upper_pos`: the sector argument in the proof of Theorem 19.4.8 (excluding upper overlap).
* `wallBz_pos_of_high`, `wallAz_pos_of_high`: the monotonicity of the abscissa `L_y(t)` of the
  inner `β`-wall at height `y ≥ 1 − cos a` on `(0, a]` (proof of Theorem 19.4.8), and the
  reflected statement.
* `exists_first_zero`, `exists_last_zero`, and the one-sided sign lemmas used for the
  crossings of Section 19.4.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## One-sided signs from a derivative -/

theorem ev_right_lt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : f' < 0) :
    ∀ᶠ y in 𝓝[>] x, f y < f x := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE x)
  filter_upwards [ht.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hxy' : 0 < y - x := sub_pos.2 hxy
  by_contra hc; push Not at hc
  exact absurd hy (not_lt.2 (div_nonneg (by linarith) hxy'.le))

theorem ev_left_gt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : f' < 0) :
    ∀ᶠ y in 𝓝[<] x, f x < f y := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsLT_le_nhdsNE x)
  filter_upwards [ht.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hxy' : y - x < 0 := sub_neg.2 hxy
  by_contra hc; push Not at hc
  exact absurd hy (not_lt.2 (div_nonneg_of_nonpos (by linarith) hxy'.le))

theorem ev_right_gt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f') :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  filter_upwards [ev_right_lt hf.neg (by linarith)] with y hy
  exact neg_lt_neg_iff.1 hy

theorem ev_left_lt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f') :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  filter_upwards [ev_left_gt hf.neg (by linarith)] with y hy
  exact neg_lt_neg_iff.1 hy

theorem ev_lt_of_continuousAt {g : ℝ → ℝ} {x c : ℝ} (hg : ContinuousAt g x) (h : g x < c) :
    ∀ᶠ y in 𝓝 x, g y < c :=
  hg.eventually (gt_mem_nhds h)

/-! ## First and last zeros -/

/-- The first zero of a continuous function that starts positive. -/
theorem exists_first_zero {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r))
    (hl : 0 < f l) (hr : f r ≤ 0) :
    ∃ τ ∈ Ioc l r, f τ = 0 ∧ ∀ s ∈ Ico l τ, 0 < f s := by
  set S := Icc l r ∩ f ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨r, ⟨hlr, le_rfl⟩, hr⟩
  have hSb : BddBelow S := ⟨l, fun s hs => hs.1.1⟩
  have hτ : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set τ := sInf S
  have hlow : ∀ s ∈ Ico l τ, 0 < f s := by
    intro s hs; by_contra h; push Not at h
    have : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, h⟩
    exact absurd (csInf_le hSb this) (not_le.2 hs.2)
  have hτl : l < τ := by
    rcases eq_or_lt_of_le hτ.1.1 with h | h
    · have h2 : f τ ≤ 0 := hτ.2
      rw [← h] at h2; linarith
    · exact h
  refine ⟨τ, ⟨hτl, hτ.1.2⟩, ?_, hlow⟩
  have hcont : ContinuousOn f (Icc l τ) := hf.mono (Icc_subset_Icc le_rfl hτ.1.2)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hτl.le hcont ⟨hτ.2, hl.le⟩
  have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans hτ.1.2⟩, show f s ≤ 0 from hfs.le⟩
  have : s = τ := le_antisymm hs.2 (csInf_le hSb hsS)
  rw [← this]; exact hfs

/-- The last zero of a continuous function that ends positive. -/
theorem exists_last_zero {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r))
    (hl : f l ≤ 0) (hr : 0 < f r) :
    ∃ τ ∈ Ico l r, f τ = 0 ∧ ∀ s ∈ Ioc τ r, 0 < f s := by
  set S := Icc l r ∩ f ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨l, ⟨le_rfl, hlr⟩, hl⟩
  have hSb : BddAbove S := ⟨r, fun s hs => hs.1.2⟩
  have hτ : sSup S ∈ S := hSc.csSup_mem hSne hSb
  set τ := sSup S
  have hup : ∀ s ∈ Ioc τ r, 0 < f s := by
    intro s hs; by_contra h; push Not at h
    have : s ∈ S := ⟨⟨hτ.1.1.trans hs.1.le, hs.2⟩, h⟩
    exact absurd (le_csSup hSb this) (not_le.2 hs.1)
  have hτr : τ < r := by
    rcases eq_or_lt_of_le hτ.1.2 with h | h
    · have h2 : f τ ≤ 0 := hτ.2
      rw [h] at h2; linarith
    · exact h
  refine ⟨τ, ⟨hτ.1.1, hτr⟩, ?_, hup⟩
  have hcont : ContinuousOn f (Icc τ r) := hf.mono (Icc_subset_Icc hτ.1.1 le_rfl)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hτr.le hcont ⟨hτ.2, hr.le⟩
  have hsS : s ∈ S := ⟨⟨hτ.1.1.trans hs.1, hs.2⟩, show f s ≤ 0 from hfs.le⟩
  have : s = τ := le_antisymm (le_csSup hSb hsS) hs.1
  rw [← this]; exact hfs

/-! ## The adapted cuts (Section 19.4) -/

theorem adaptL_mem {φ m : ℝ} (hφm : φ ≤ m) : adaptL θ K φ m ∈ Icc φ m := by
  have hne : ({t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0} : Set ℝ).Nonempty :=
    ⟨φ, ⟨le_rfl, hφm⟩, fun x hx => absurd hx.2 (not_lt.2 hx.1)⟩
  have hb : BddAbove {t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0} :=
    ⟨m, fun t ht => ht.1.2⟩
  exact ⟨le_csSup hb ⟨⟨le_rfl, hφm⟩, fun x hx => absurd hx.2 (not_lt.2 hx.1)⟩,
    csSup_le hne fun t ht => ht.1.2⟩

theorem armF_neg_of_lt_adaptL {φ m : ℝ} (hφm : φ ≤ m) {x : ℝ}
    (hx : x ∈ Ico φ (adaptL θ K φ m)) : armF θ K x < 0 := by
  have hne : ({t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0} : Set ℝ).Nonempty :=
    ⟨φ, ⟨le_rfl, hφm⟩, fun x hx => absurd hx.2 (not_lt.2 hx.1)⟩
  obtain ⟨t, ht, hxt⟩ := exists_lt_of_lt_csSup hne hx.2
  exact ht.2 x ⟨hx.1, hxt⟩

theorem adaptR_mem {χ m : ℝ} (hmχ : m ≤ χ) : adaptR θ K χ m ∈ Icc m χ := by
  have hne : ({t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0} : Set ℝ).Nonempty :=
    ⟨χ, ⟨hmχ, le_rfl⟩, fun x hx => absurd hx.2 (not_le.2 hx.1)⟩
  have hb : BddBelow {t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0} :=
    ⟨m, fun t ht => ht.1.1⟩
  exact ⟨le_csInf hne fun t ht => ht.1.1,
    csInf_le hb ⟨⟨hmχ, le_rfl⟩, fun x hx => absurd hx.2 (not_le.2 hx.1)⟩⟩

theorem armG_neg_of_adaptR_lt {χ m : ℝ} (hmχ : m ≤ χ) {x : ℝ}
    (hx : x ∈ Ioc (adaptR θ K χ m) χ) : armG θ K x < 0 := by
  have hne : ({t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0} : Set ℝ).Nonempty :=
    ⟨χ, ⟨hmχ, le_rfl⟩, fun x hx => absurd hx.2 (not_le.2 hx.1)⟩
  obtain ⟨t, ht, hxt⟩ := exists_lt_of_csInf_lt hne hx.1
  exact ht.2 x ⟨hxt, hx.2⟩

/-! ## Condition (M) forces nonnegative arms -/

theorem wallAz_innerC_self (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    wallAz θ K (innerC θ K t) t = 0 := by simp [wallAz]

theorem wallBz_innerC_self (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    wallBz θ K (innerC θ K t) t = 0 := by simp [wallBz]

/-- Condition (M) on `[a, b]` forces `F ≥ 0` on `[a, b]`: `t ↦ A_{q(t)}(r)` vanishes at `t = r`
with derivative `q'(r) · u_α(r) = −sF(r)`, and (M) makes it negative for `r < t ≤ b`. -/
theorem armF_nonneg_of_M (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < θ) (hM : TwoTimeM θ K a b) {r : ℝ}
    (hr : r ∈ Icc a b) : 0 ≤ armF θ K r := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have key : ∀ r ∈ Ico a b, 0 ≤ armF θ K r := by
    intro r hr
    by_contra hneg; push Not at hneg
    have hrI : r ∈ Ioo 0 θ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hq := hasDerivAt_innerC_reg hθ1 hθπ hK hrI
    have hf : HasDerivAt (fun t => wallAz θ K (innerC θ K t) r) (-(sin θ * armF θ K r)) r := by
      have := (hq.sub_const (innerC θ K r)).inner ℝ (hasDerivAt_const r (u (al θ r)))
      unfold wallAz
      refine this.congr_deriv ?_
      rw [inner_zero_right, zero_add, inner_deriv_u_al]
    have hev := ev_right_gt hf (by nlinarith)
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT hr.2)).exists
    have h1 := (hM r t hr.1 htI.1 htI.2.le).1
    rw [wallAz_innerC_self] at ht
    linarith
  rcases eq_or_lt_of_le hr.2 with h | h
  · rw [h]
    have hc : ContinuousWithinAt (armF θ K) (Ico a b) b :=
      ((continuousOn_armF_reg hθ1 hθπ hK) b ⟨by linarith, hb.le⟩).mono
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ContinuousWithinAt.closure_le (by rw [closure_Ico hab.ne]; exact ⟨hab.le, le_rfl⟩)
      continuousWithinAt_const hc key
  · exact key r ⟨hr.1, h⟩

/-- Condition (M) on `[a, b]` forces `G ≥ 0` on `[a, b]`: `r ↦ B_{q(r)}(t)` vanishes at `r = t`
with derivative `q'(t) · u_β(t) = sG(t)`, and (M) makes it negative for `a ≤ r < t`. -/
theorem armG_nonneg_of_M (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < θ) (hM : TwoTimeM θ K a b) {t : ℝ}
    (ht : t ∈ Icc a b) : 0 ≤ armG θ K t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have key : ∀ t ∈ Ioc a b, 0 ≤ armG θ K t := by
    intro t ht
    by_contra hneg; push Not at hneg
    have htI : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq := hasDerivAt_innerC_reg hθ1 hθπ hK htI
    have hf : HasDerivAt (fun r => wallBz θ K (innerC θ K r) t) (sin θ * armG θ K t) t := by
      have := (hq.sub_const (innerC θ K t)).inner ℝ (hasDerivAt_const t (u (be t)))
      unfold wallBz
      refine this.congr_deriv ?_
      rw [inner_zero_right, zero_add, inner_deriv_u_be]
    have hev := ev_left_gt hf (by nlinarith)
    obtain ⟨r, hr, hrI⟩ := (hev.and (Ioo_mem_nhdsLT ht.1)).exists
    have h1 := (hM r t hrI.1.le hrI.2 ht.2).2
    rw [wallBz_innerC_self] at hr
    linarith
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    have hc : ContinuousWithinAt (armG θ K) (Ioc a b) a :=
      ((continuousOn_armG_reg hθ1 hθπ hK) a ⟨by linarith, by linarith⟩).mono
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ContinuousWithinAt.closure_le (by rw [closure_Ioc hab.ne]; exact ⟨le_rfl, hab.le⟩)
      continuousWithinAt_const hc key
  · exact key t ⟨h, ht.2⟩

/-! ## Disjointness of the upper rays under (M) -/

theorem inner_v_u_sin (x y : ℝ) : ⟪v x, u y⟫ = sin (y - x) := by
  rw [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, sin_sub]; ring

theorem wallAz_add_v_al_other (θ : ℝ) (K : Set ℝ²) (t t' μ : ℝ) :
    wallAz θ K (innerC θ K t' + μ • v (al θ t')) t =
      wallAz θ K (innerC θ K t') t + μ * sin (t - t') := by
  unfold wallAz
  rw [show innerC θ K t' + μ • v (al θ t') - innerC θ K t =
    (innerC θ K t' - innerC θ K t) + μ • v (al θ t') by abel, inner_add_left, inner_smul_left,
    inner_v_u_sin, show al θ t - al θ t' = t - t' by unfold al; ring]
  simp

theorem wallBz_add_v_be_other (θ : ℝ) (K : Set ℝ²) (t t' l₁ : ℝ) :
    wallBz θ K (innerC θ K t + l₁ • v (be t)) t' =
      wallBz θ K (innerC θ K t) t' + l₁ * sin (t' - t) := by
  unfold wallBz
  rw [show innerC θ K t + l₁ • v (be t) - innerC θ K t' =
    (innerC θ K t - innerC θ K t') + l₁ • v (be t) by abel, inner_add_left, inner_smul_left,
    inner_v_u_sin, show be t' - be t = t' - t by unfold be; ring]
  simp

/-- Under (M), upper `α`-rays of different times are disjoint. -/
theorem fanA_ne_of_lt {a b : ℝ} (hM : TwoTimeM θ K a b) (hba : b - a < π) {t t' μ μ' : ℝ}
    (ht : a ≤ t) (htt' : t < t') (ht' : t' ≤ b) (hμ' : 0 < μ') :
    innerC θ K t + μ • v (al θ t) ≠ innerC θ K t' + μ' • v (al θ t') := by
  intro he
  have h1 := wallAz_add_v_al θ K t μ
  rw [he, wallAz_add_v_al_other] at h1
  have h2 := (hM t t' ht htt' ht').1
  have h3 : 0 < sin (t' - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : sin (t - t') = -sin (t' - t) := by rw [← sin_neg]; ring_nf
  rw [this] at h1
  nlinarith

/-- Under (M), upper `β`-rays of different times are disjoint. -/
theorem fanB_ne_of_lt {a b : ℝ} (hM : TwoTimeM θ K a b) (hba : b - a < π) {t t' l₁ l₂ : ℝ}
    (ht : a ≤ t) (htt' : t < t') (ht' : t' ≤ b) (hl₁ : l₁ < 0) :
    innerC θ K t + l₁ • v (be t) ≠ innerC θ K t' + l₂ • v (be t') := by
  intro he
  have h1 := wallBz_add_v_be θ K t' l₂
  rw [← he, wallBz_add_v_be_other] at h1
  have h2 := (hM t t' ht htt' ht').2
  have h3 : 0 < sin (t' - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  nlinarith

theorem eq_of_add_v_eq {q : ℝ²} {ψ μ μ' : ℝ} (h : q + μ • v ψ = q + μ' • v ψ) : μ = μ' := by
  have h' := congrArg (fun w => ⟪w - q, v ψ⟫) h
  simpa [inner_smul_left, norm_v] using h'

theorem ext_two' {p p' : ℝ²} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) : p = p' := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- **Injectivity of the upper `α`-fan** under (M). -/
theorem injOn_fanA_up {a b : ℝ} (hM : TwoTimeM θ K a b) (hba : b - a < π) :
    InjOn (fanA θ K) {p : ℝ² | p 0 ∈ Icc a b ∧ 0 < p 1} := by
  intro p hp p' hp' he
  simp only [fanA] at he
  rcases lt_trichotomy (p 0) (p' 0) with h | h | h
  · exact absurd he (fanA_ne_of_lt hM hba hp.1.1 h hp'.1.2 hp'.2)
  · rw [h] at he
    exact ext_two' h (eq_of_add_v_eq he)
  · exact absurd he.symm (fanA_ne_of_lt hM hba hp'.1.1 h hp.1.2 hp.2)

/-- **Injectivity of the upper `β`-fan** under (M). -/
theorem injOn_fanB_up {a b : ℝ} (hM : TwoTimeM θ K a b) (hba : b - a < π) :
    InjOn (fanB θ K) {p : ℝ² | p 0 ∈ Icc a b ∧ p 1 < 0} := by
  intro p hp p' hp' he
  simp only [fanB] at he
  rcases lt_trichotomy (p 0) (p' 0) with h | h | h
  · exact absurd he (fanB_ne_of_lt hM hba hp.1.1 h hp'.1.2 hp.2)
  · rw [h] at he
    exact ext_two' h (eq_of_add_v_eq he)
  · exact absurd he.symm (fanB_ne_of_lt hM hba hp'.1.1 h hp.1.2 hp'.2)

/-! ## The region `D` of Lemma 19.4.5 -/

/-- `sin b · w · u_α(a) + sin(θ − a) · w · u_β(b) = sin(θ − a + b) w₂`. -/
theorem kappa_identity (θ a b : ℝ) (w : ℝ²) :
    sin b * ⟪w, u (al θ a)⟫ + sin (θ - a) * ⟪w, u (be b)⟫ = sin (θ - a + b) * w 1 := by
  rw [Acute.inner_u_al, Acute.inner_u_be, sin_add]; ring

theorem wallAz_q_le {a b : ℝ} (hM : TwoTimeM θ K a b) {t : ℝ} (ht : t ∈ Icc a b) :
    wallAz θ K (innerC θ K t) a ≤ 0 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, wallAz_innerC_self]
  · exact (hM a t le_rfl h ht.2).1.le

theorem wallBz_q_le {a b : ℝ} (hM : TwoTimeM θ K a b) {t : ℝ} (ht : t ∈ Icc a b) :
    wallBz θ K (innerC θ K t) b ≤ 0 := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h, wallBz_innerC_self]
  · exact (hM t b ht.1 h le_rfl).2.le

theorem inner_sub_innerC_al (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t a : ℝ) :
    ⟪z - innerC θ K t, u (al θ a)⟫ = wallAz θ K z a - wallAz θ K (innerC θ K t) a := by
  unfold wallAz; rw [← inner_sub_left]; congr 1; abel

theorem inner_sub_innerC_be (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t b : ℝ) :
    ⟪z - innerC θ K t, u (be b)⟫ = wallBz θ K z b - wallBz θ K (innerC θ K t) b := by
  unfold wallBz; rw [← inner_sub_left]; congr 1; abel

/-- The region `D = {A_z(a) > 0, B_z(b) > 0}` lies entirely above or entirely below the corner
path over `[a, b]`, according to the sign of `sin(θ − a + b)`. -/
theorem D_split {a b : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (ha : 0 < a) (hab : a ≤ b) (hb : b < θ)
    (hM : TwoTimeM θ K a b) {z : ℝ²} (hA : 0 < wallAz θ K z a) (hB : 0 < wallBz θ K z b) :
    (0 < sin (θ - a + b) ∧ ∀ t ∈ Icc a b, cornerH θ K t < z 1) ∨
      (sin (θ - a + b) < 0 ∧ ∀ t ∈ Icc a b, z 1 < cornerH θ K t) := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : ∀ t ∈ Icc a b, 0 < sin (θ - a + b) * (z 1 - cornerH θ K t) := by
    intro t ht
    have e := kappa_identity θ a b (z - innerC θ K t)
    rw [inner_sub_innerC_al, inner_sub_innerC_be] at e
    have h1 := wallAz_q_le hM ht
    have h2 := wallBz_q_le hM ht
    have : (z - innerC θ K t) 1 = z 1 - cornerH θ K t := by simp [cornerH]
    rw [this] at e
    rw [← e]
    have : 0 < wallAz θ K z a - wallAz θ K (innerC θ K t) a := by linarith
    have : 0 < wallBz θ K z b - wallBz θ K (innerC θ K t) b := by linarith
    positivity
  rcases lt_trichotomy (sin (θ - a + b)) 0 with h | h | h
  · right; refine ⟨h, fun t ht => ?_⟩
    have := key t ht
    by_contra hc; push Not at hc
    nlinarith
  · have := key a ⟨le_rfl, hab⟩
    rw [h, zero_mul] at this
    exact absurd this (lt_irrefl 0)
  · left; refine ⟨h, fun t ht => ?_⟩
    have := key t ht
    by_contra hc; push Not at hc
    nlinarith

/-- Below the corner, a point on the nonnegative side of the `α`-wall is on the negative side
of the `β`-wall. -/
theorem wallBz_neg_of_low {t : ℝ} (ht : t ∈ Ioo 0 θ) (hθπ : θ < π) {z : ℝ²}
    (hA : 0 ≤ wallAz θ K z t) (hz : z 1 < cornerH θ K t) : wallBz θ K z t < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2]) hθπ
  have h1 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have h2 : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
  have e := sin_mul_sub_cornerH θ K z t
  have : sin θ * (z 1 - cornerH θ K t) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg h1.le hA, mul_nonneg h2.le hc]

theorem wallAz_neg_of_low {t : ℝ} (ht : t ∈ Ioo 0 θ) (hθπ : θ < π) {z : ℝ²}
    (hB : 0 ≤ wallBz θ K z t) (hz : z 1 < cornerH θ K t) : wallAz θ K z t < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2]) hθπ
  have h1 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have h2 : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
  have e := sin_mul_sub_cornerH θ K z t
  have : sin θ * (z 1 - cornerH θ K t) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg h1.le hc, mul_nonneg h2.le hB]

/-! ## The sector argument -/

theorem sector_identity (ψ₁ ψ₂ ψ : ℝ) (w : ℝ²) :
    sin (ψ₂ - ψ₁) * ⟪w, u ψ⟫ = sin (ψ₂ - ψ) * ⟪w, u ψ₁⟫ + sin (ψ - ψ₁) * ⟪w, u ψ₂⟫ := by
  simp only [inner_eq, u_coord_zero, u_coord_one, sin_sub]; ring

/-- A direction inside a sector of opening less than `π` has positive scalar product with any
vector that has positive scalar products with the two edge directions. -/
theorem inner_u_pos_of_sector {w : ℝ²} {ψ₁ ψ₂ ψ : ℝ} (h12 : ψ₂ - ψ₁ < π) (h1 : ψ₁ ≤ ψ)
    (h2 : ψ ≤ ψ₂) (hw1 : 0 < ⟪w, u ψ₁⟫) (hw2 : 0 < ⟪w, u ψ₂⟫) : 0 < ⟪w, u ψ⟫ := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; exact hw1
  have hs : 0 < sin (ψ - ψ₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs' : 0 ≤ sin (ψ₂ - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs12 : 0 < sin (ψ₂ - ψ₁) := sin_pos_of_pos_of_lt_pi (by linarith) h12
  have e := sector_identity ψ₁ ψ₂ ψ w
  have : 0 < sin (ψ₂ - ψ₁) * ⟪w, u ψ⟫ := by
    rw [e]; nlinarith [mul_nonneg hs' hw1.le, mul_pos hs hw2]
  exact pos_of_mul_pos_right this hs12.le

/-- The sector argument of the proof of Theorem 19.4.8: on `D` with `θ − a + b < π`, the wall
functions are positive throughout `[a, b]`. -/
theorem upper_pos (hθ0 : 0 < θ) {a b : ℝ} (hM : TwoTimeM θ K a b) (hκ : θ - a + b < π) {z : ℝ²}
    (hA : 0 < wallAz θ K z a) (hB : 0 < wallBz θ K z b) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < wallAz θ K z t ∧ 0 < wallBz θ K z t := by
  have hw1 : 0 < ⟪z - innerC θ K t, u (al θ a)⟫ := by
    rw [inner_sub_innerC_al]; linarith [wallAz_q_le hM ht]
  have hw2 : 0 < ⟪z - innerC θ K t, u (be b)⟫ := by
    rw [inner_sub_innerC_be]; linarith [wallBz_q_le hM ht]
  have h12 : be b - al θ a < π := by unfold be al; linarith
  constructor
  · exact inner_u_pos_of_sector h12 (by unfold al; linarith [ht.1])
      (by unfold al be; linarith [ht.2, hκ]) hw1 hw2
  · exact inner_u_pos_of_sector h12 (by unfold al be; linarith [ht.1, hκ])
      (by unfold be; linarith [ht.2]) hw1 hw2

/-! ## Monotonicity of the wall abscissae above `1 − cos` -/

theorem vtx_one_le (hK : IsCapI θ K) (ψ : ℝ) : (vtxP K ψ) 1 ≤ 1 ∧ (vtxM K ψ) 1 ≤ 1 :=
  ⟨(hK.subset (vtxP_mem hK.isCompact hK.nonempty ψ)).2,
    (hK.subset (vtxM_mem hK.isCompact hK.nonempty ψ)).2⟩

/-- The derivative numerator of `B_z(t) / sin t`: `B' sin t − B cos t = c₂ − cos t − z₂`,
with `c = v⁺_K(β(t))` the contact point. -/
theorem wallBz_deriv_num (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    (⟪z - innerC θ K t, v (be t)⟫ - sin θ * armG θ K t) * sin t - wallBz θ K z t * cos t =
      (vtxP K (be t)) 1 - cos t - z 1 := by
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hG : sin θ * armG θ K t = edgeMax K (be t) - ⟪innerC θ K t, v (be t)⟫ := by
    unfold armG; field_simp
  rw [hG, wallBz_eq hθ1 hθπ, ← inner_vtxP_v, ← inner_vtxP_u, inner_sub_left]
  simp only [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, cos_be, sin_be]
  linear_combination ((vtxP K (be t)) 1 - z 1) * sin_sq_add_cos_sq t

/-- The derivative numerator of `A_z(t) / sin(θ − t)`:
`A' sin(θ − t) + A cos(θ − t) = z₂ + cos(θ − t) − c₂`, with `c = v⁻_K(α(t))`. -/
theorem wallAz_deriv_num (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    (sin θ * armF θ K t + ⟪z - innerC θ K t, v (al θ t)⟫) * sin (θ - t) +
        wallAz θ K z t * cos (θ - t) = z 1 + cos (θ - t) - (vtxM K (al θ t)) 1 := by
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hF : sin θ * armF θ K t = ⟪innerC θ K t, v (al θ t)⟫ - edgeMin K (al θ t) := by
    unfold armF; field_simp
  rw [hF, wallAz_eq hθ1 hθπ, ← inner_vtxM_v, ← inner_vtxM_u, inner_sub_left]
  simp only [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, cos_al, sin_al]
  linear_combination (z 1 - (vtxM K (al θ t)) 1) * sin_sq_add_cos_sq (θ - t)

/-- If `z₂ > 1 − cos a` and `B_z(a) > 0`, then `B_z > 0` on `(0, a]`: the function
`B_z(t)/sin t = L_y(t) − z₁` (with `y = z₂`) is nonincreasing there, as its derivative is
`(h_β(t) − cos t − y)/sin² t ≤ 0` (proof of Theorem 19.4.8, with `h_β ≤ 1`). -/
theorem wallBz_pos_of_high (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {a : ℝ}
    (haθ : a < θ) {z : ℝ²} (hB : 0 < wallBz θ K z a) (hz : 1 - cos a < z 1) {t : ℝ}
    (ht : t ∈ Ioc 0 a) : 0 < wallBz θ K z t := by
  have hC := hK.isCap
  have hsin : ∀ x ∈ Icc t a, 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hx.1]) (by linarith [hx.2, pi_pos])
  set g : ℝ → ℝ := fun x => wallBz θ K z x / sin x
  have hcont : ContinuousOn g (Icc t a) :=
    ((continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z).continuousOn).div
      continuous_sin.continuousOn fun x hx => (hsin x hx).ne'
  have hd : ∀ x ∈ Ico t a, HasDerivWithinAt g
      (((⟪z - innerC θ K x, v (be x)⟫ - sin θ * armG θ K x) * sin x - wallBz θ K z x * cos x) /
        sin x ^ 2) (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Ioo 0 θ := ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩
    exact ((hasDerivAt_wallBz_reg hθ1 hθπ hK z hxI).div (hasDerivAt_sin x)
      (hsin x ⟨hx.1, hx.2.le⟩).ne').hasDerivWithinAt
  have hneg : ∀ x ∈ Ico t a,
      ((⟪z - innerC θ K x, v (be x)⟫ - sin θ * armG θ K x) * sin x - wallBz θ K z x * cos x) /
        sin x ^ 2 ≤ 0 := by
    intro x hx
    rw [wallBz_deriv_num hθ1 hθπ]
    have h1 := (vtx_one_le hC (be x)).1
    have h2 : cos a ≤ cos x := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1, hx.1])
      (by linarith [pi_pos]) hx.2.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hle := le_of_hasDerivWithinAt_Ioi_nonpos ht.2 hcont hd hneg
  have hga : 0 < g a := div_pos hB (hsin a ⟨ht.2, le_rfl⟩)
  have hgt : 0 < g t := lt_of_lt_of_le hga hle
  exact (div_pos_iff_of_pos_right (hsin t ⟨le_rfl, ht.2⟩)).1 hgt

/-- If `z₂ > 1 − cos(θ − b)` and `A_z(b) > 0`, then `A_z > 0` on `[b, θ)`: the reflected
statement of `wallBz_pos_of_high`. -/
theorem wallAz_pos_of_high (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {b : ℝ}
    (hb0 : 0 < b) {z : ℝ²} (hA : 0 < wallAz θ K z b) (hz : 1 - cos (θ - b) < z 1) {t : ℝ}
    (ht : t ∈ Ico b θ) : 0 < wallAz θ K z t := by
  have hC := hK.isCap
  have hsin : ∀ x ∈ Icc b t, 0 < sin (θ - x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.2, hx.2]) (by linarith [hx.1, pi_pos])
  set g : ℝ → ℝ := fun x => wallAz θ K z x / sin (θ - x)
  have hcont : ContinuousOn g (Icc b t) :=
    ((continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z).continuousOn).div
      ((continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn)
      fun x hx => (hsin x hx).ne'
  have hd : ∀ x ∈ Ioc b t, HasDerivWithinAt g
      (((sin θ * armF θ K x + ⟪z - innerC θ K x, v (al θ x)⟫) * sin (θ - x) -
        wallAz θ K z x * (-cos (θ - x))) / sin (θ - x) ^ 2) (Iio x) x := by
    intro x hx
    have hxI : x ∈ Ioo 0 θ := ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
    have hsd : HasDerivAt (fun y => sin (θ - y)) (-cos (θ - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub θ).sin
    exact ((hasDerivAt_wallAz_reg hθ1 hθπ hK z hxI).div hsd
      (hsin x ⟨hx.1.le, hx.2⟩).ne').hasDerivWithinAt
  have hpos : ∀ x ∈ Ioc b t,
      0 ≤ ((sin θ * armF θ K x + ⟪z - innerC θ K x, v (al θ x)⟫) * sin (θ - x) -
        wallAz θ K z x * (-cos (θ - x))) / sin (θ - x) ^ 2 := by
    intro x hx
    rw [show ∀ p q r w : ℝ, p * q - r * (-w) = p * q + r * w from fun p q r w => by ring,
      wallAz_deriv_num hθ1 hθπ]
    have h1 := (vtx_one_le hC (al θ x)).2
    have h2 : cos (θ - b) ≤ cos (θ - x) := cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hx.2, ht.2]) (by linarith [pi_pos]) (by linarith [hx.1])
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hle := le_of_hasDerivWithinAt_Iio_nonneg ht.1 hcont hd hpos
  have hgb : 0 < g b := div_pos hA (hsin b ⟨le_rfl, ht.1⟩)
  have hgt : 0 < g t := lt_of_lt_of_le hgb hle
  exact (div_pos_iff_of_pos_right (hsin t ⟨ht.1, le_rfl⟩)).1 hgt

/-! ## Crossings of a wall -/

theorem mem_niche_of_wedge {z : ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ) (hz : z ∈ wedgeS θ K t) :
    z ∈ nicheI θ K :=
  mem_iUnion₂.2 ⟨t, ht, hz⟩

/-- A crossing of the `α`-wall below the corner with `A_z' < 0` enters the wedge. -/
theorem wedge_right_of_crossA (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {z : ℝ²} {τ : ℝ} (hτ : τ ∈ Ioo 0 θ) (hA : wallAz θ K z τ = 0) (hB : wallBz θ K z τ < 0)
    (hd : sin θ * armF θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫ < 0) :
    ∀ᶠ t in 𝓝[>] τ, z ∈ wedgeS θ K t := by
  have hC := hK.isCap
  have h1 := ev_right_lt (hasDerivAt_wallAz_reg hθ1 hθπ hK z hτ) hd
  have h2 : ∀ᶠ t in 𝓝 τ, wallBz θ K z t < 0 := ev_lt_of_continuousAt
    (continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z).continuousAt hB
  filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht1 ht2
  rw [mem_wedgeS_iff hθ1 hθπ]
  exact ⟨by rw [hA] at ht1; exact ht1, ht2⟩

/-- A crossing of the `α`-wall below the corner with `A_z' > 0` leaves the wedge. -/
theorem wedge_left_of_crossA (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {z : ℝ²} {τ : ℝ} (hτ : τ ∈ Ioo 0 θ) (hA : wallAz θ K z τ = 0) (hB : wallBz θ K z τ < 0)
    (hd : 0 < sin θ * armF θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫) :
    ∀ᶠ t in 𝓝[<] τ, z ∈ wedgeS θ K t := by
  have hC := hK.isCap
  have h1 := ev_left_lt (hasDerivAt_wallAz_reg hθ1 hθπ hK z hτ) hd
  have h2 : ∀ᶠ t in 𝓝 τ, wallBz θ K z t < 0 := ev_lt_of_continuousAt
    (continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z).continuousAt hB
  filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht1 ht2
  rw [mem_wedgeS_iff hθ1 hθπ]
  exact ⟨by rw [hA] at ht1; exact ht1, ht2⟩

/-- A crossing of the `β`-wall below the corner with `B_z' < 0` enters the wedge. -/
theorem wedge_right_of_crossB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {z : ℝ²} {τ : ℝ} (hτ : τ ∈ Ioo 0 θ) (hB : wallBz θ K z τ = 0) (hA : wallAz θ K z τ < 0)
    (hd : ⟪z - innerC θ K τ, v (be τ)⟫ - sin θ * armG θ K τ < 0) :
    ∀ᶠ t in 𝓝[>] τ, z ∈ wedgeS θ K t := by
  have hC := hK.isCap
  have h1 := ev_right_lt (hasDerivAt_wallBz_reg hθ1 hθπ hK z hτ) hd
  have h2 : ∀ᶠ t in 𝓝 τ, wallAz θ K z t < 0 := ev_lt_of_continuousAt
    (continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z).continuousAt hA
  filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht1 ht2
  rw [mem_wedgeS_iff hθ1 hθπ]
  exact ⟨ht2, by rw [hB] at ht1; exact ht1⟩

/-- A crossing of the `β`-wall below the corner with `B_z' > 0` leaves the wedge. -/
theorem wedge_left_of_crossB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {z : ℝ²} {τ : ℝ} (hτ : τ ∈ Ioo 0 θ) (hB : wallBz θ K z τ = 0) (hA : wallAz θ K z τ < 0)
    (hd : 0 < ⟪z - innerC θ K τ, v (be τ)⟫ - sin θ * armG θ K τ) :
    ∀ᶠ t in 𝓝[<] τ, z ∈ wedgeS θ K t := by
  have hC := hK.isCap
  have h1 := ev_left_lt (hasDerivAt_wallBz_reg hθ1 hθπ hK z hτ) hd
  have h2 : ∀ᶠ t in 𝓝 τ, wallAz θ K z t < 0 := ev_lt_of_continuousAt
    (continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z).continuousAt hA
  filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht1 ht2
  rw [mem_wedgeS_iff hθ1 hθπ]
  exact ⟨ht2, by rw [hB] at ht1; exact ht1⟩

/-! ## Continuous extensions of the arms -/

/-- `F` extended continuously by its end values outside `[0, θ]`. -/
def armFc (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := armF θ K (max 0 (min t θ))

/-- `G` extended continuously by its end values outside `[0, θ]`. -/
def armGc (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := armG θ K (max 0 (min t θ))

theorem clamp_mem (hθ : 0 ≤ θ) (t : ℝ) : max 0 (min t θ) ∈ Icc 0 θ :=
  ⟨le_max_left _ _, max_le hθ (min_le_right _ _)⟩

theorem clamp_eq {t : ℝ} (ht : t ∈ Icc 0 θ) : max 0 (min t θ) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem armFc_eq {t : ℝ} (ht : t ∈ Icc 0 θ) : armFc θ K t = armF θ K t := by
  rw [armFc, clamp_eq ht]

theorem armGc_eq {t : ℝ} (ht : t ∈ Icc 0 θ) : armGc θ K t = armG θ K t := by
  rw [armGc, clamp_eq ht]

theorem continuous_armFc (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    Continuous (armFc θ K) :=
  (continuousOn_armF_reg hθ1 hθπ hK).comp_continuous (by fun_prop)
    (clamp_mem (by linarith [pi_pos]))

theorem continuous_armGc (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    Continuous (armGc θ K) :=
  (continuousOn_armG_reg hθ1 hθπ hK).comp_continuous (by fun_prop)
    (clamp_mem (by linarith [pi_pos]))

end AngledSofa.Obtuse.PatternI
