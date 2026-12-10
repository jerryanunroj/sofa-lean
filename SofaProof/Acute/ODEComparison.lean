import Mathlib

/-!
# Lemma 7.4.1 (quarter-turn comparison): the analysis

This file proves the analytic content of **Lemma 7.4.1** of the paper. It depends only on
Mathlib; `SofaProof/Acute/ODE.lean` restates the results in the form frozen in
`SofaProof/Acute/Interfaces.lean`.

Let `b > 0` and `a + b > 0`. The weights of the printed proof solve `p' = -a p - b q`,
`q' = b p + a q` and have angle `ϕ` with `ϕ' = b + a sin (2ϕ)`. We construct them explicitly.
Put `w(ψ) = b + a sin (2ψ)` and `G(x) = ∫_0^x dψ / w(ψ)` (with the integrand capped below by
`m = min(b, a + b)`, which changes nothing on `[0, π/2]`). Then `G` is an increasing bijection of
`ℝ` with `G(π/2) = T*`, its inverse `ϕ` is the angle, and

  `p = cos ϕ / √(w ∘ ϕ)`,  `q = sin ϕ / √(w ∘ ϕ)`

solve the linear system on `[0, T*]`.

The printed proof concludes with uniqueness for the linear system. We replace that step by a
second weight in reversed time, `p(β - t) V - q(β - t) U`, which is also monotone. Since
`w(π/2 - ψ) = w(ψ)`, the angles satisfy `ϕ(s) + ϕ(t) < π/2` when `s + t < T*`, and the two
weighted identities then force `U = V = 0` pointwise.
-/

noncomputable section

namespace AngledSofa.Acute.ODE

open Real Set MeasureTheory Filter Topology intervalIntegral

/-! ## Two facts about absolutely continuous functions -/

/-- An absolutely continuous function whose derivative is almost everywhere nonpositive on
`(α, β)` is antitone on `[α, β]`. -/
theorem ac_antitone {f : ℝ → ℝ} {α β : ℝ} (hf : AbsolutelyContinuousOnInterval f α β)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo α β → deriv f t ≤ 0) :
    ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ≤ y → f y ≤ f x := by
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ uIcc α β := by
    rw [uIcc_of_le hxy, uIcc_of_le (hx.1.trans (hxy.trans hy.2))]
    exact Icc_subset_Icc hx.1 hy.2
  have h1 := (hf.mono hsub).integral_deriv_eq_sub
  have h2 : 0 ≤ ∫ t in x..y, -deriv f t := by
    apply integral_nonneg_of_ae_restrict hxy
    rw [EventuallyLE, ← ae_restrict_congr_set Ioo_ae_eq_Icc,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hd] with t ht htxy
    have := ht ⟨lt_of_le_of_lt hx.1 htxy.1, lt_of_lt_of_le htxy.2 hy.2⟩
    simp only [Pi.zero_apply]
    linarith
  rw [intervalIntegral.integral_neg] at h2
  linarith

/-- An absolutely continuous function whose derivative is almost everywhere nonnegative on
`(α, β)` is monotone on `[α, β]`. -/
theorem ac_monotone {f : ℝ → ℝ} {α β : ℝ} (hf : AbsolutelyContinuousOnInterval f α β)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo α β → 0 ≤ deriv f t) :
    ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ≤ y → f x ≤ f y := by
  intro x hx y hy hxy
  have := ac_antitone (f := fun t => -f t) hf.neg ?_ x hx y hy hxy
  · linarith
  · filter_upwards [hd] with t ht hmem
    have := ht hmem
    rw [deriv.fun_neg]
    linarith

/-- A function with a continuous derivative on `[c, d]` is absolutely continuous there. -/
theorem ac_of_hasDerivAt {f f' : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ∀ x ∈ Icc c d, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc c d)) :
    AbsolutelyContinuousOnInterval f c d := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal)
  rw [uIcc_of_le hcd]
  apply (convex_Icc c d).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt)
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hC x hx).trans (le_max_left _ _)

/-! ## The angle `ϕ` and the weights `p`, `q` -/

/-- `w(ψ) = b + a sin (2ψ)`, the angular speed of Lemma 7.4.1 at angle `ψ`. -/
def wf (a b ψ : ℝ) : ℝ := b + a * sin (2 * ψ)

/-- `m = min(b, a + b)`, the minimum of `w` on `[0, π/2]`. -/
def mlow (a b : ℝ) : ℝ := min b (a + b)

/-- The integrand `1 / max(w, m)`: it equals `1 / w` on `[0, π/2]` and is positive and
continuous on `ℝ`. -/
def hf (a b ψ : ℝ) : ℝ := 1 / max (wf a b ψ) (mlow a b)

/-- `G(x) = ∫_0^x hf`, the time the angle needs to reach `x` (for `0 ≤ x ≤ π/2`). -/
def Gf (a b x : ℝ) : ℝ := ∫ ψ in (0 : ℝ)..x, hf a b ψ

/-- The angle `ϕ = G⁻¹`. -/
def phi (a b : ℝ) : ℝ → ℝ := Function.invFun (Gf a b)

/-- `T* = G(π/2)`. -/
def Tstar (a b : ℝ) : ℝ := Gf a b (π / 2)

/-- The first weight `p = cos ϕ / √(w ∘ ϕ)`. -/
def pw (a b t : ℝ) : ℝ := cos (phi a b t) / √(wf a b (phi a b t))

/-- The second weight `q = sin ϕ / √(w ∘ ϕ)`. -/
def qw (a b t : ℝ) : ℝ := sin (phi a b t) / √(wf a b (phi a b t))

section weights

variable {a b : ℝ} (hb : 0 < b) (hab : 0 < a + b)
include hb hab

theorem mlow_pos : 0 < mlow a b := lt_min hb hab

omit hb hab in
theorem wf_ge {ψ : ℝ} (hψ : ψ ∈ Icc 0 (π / 2)) : mlow a b ≤ wf a b ψ := by
  have h0 : 0 ≤ sin (2 * ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have h1 : sin (2 * ψ) ≤ 1 := sin_le_one _
  unfold wf mlow
  rcases le_or_gt 0 a with ha | ha
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

omit hb hab in
theorem max_wf_eq {ψ : ℝ} (hψ : ψ ∈ Icc 0 (π / 2)) : max (wf a b ψ) (mlow a b) = wf a b ψ :=
  max_eq_left (wf_ge hψ)

theorem wf_pos {ψ : ℝ} (hψ : ψ ∈ Icc 0 (π / 2)) : 0 < wf a b ψ :=
  (mlow_pos hb hab).trans_le (wf_ge hψ)

theorem hf_pos (ψ : ℝ) : 0 < hf a b ψ :=
  one_div_pos.2 ((mlow_pos hb hab).trans_le (le_max_right _ _))

theorem hf_continuous : Continuous (hf a b) := by
  unfold hf wf
  refine continuous_const.div (by fun_prop) (fun ψ => ?_)
  exact ((mlow_pos hb hab).trans_le (le_max_right _ _)).ne'

theorem hf_ge (ψ : ℝ) : 1 / (|a| + b + mlow a b) ≤ hf a b ψ := by
  unfold hf
  have hm := mlow_pos hb hab
  apply one_div_le_one_div_of_le ((mlow_pos hb hab).trans_le (le_max_right _ _))
  apply max_le
  · unfold wf
    have : a * sin (2 * ψ) ≤ |a| := by
      calc a * sin (2 * ψ) ≤ |a * sin (2 * ψ)| := le_abs_self _
        _ = |a| * |sin (2 * ψ)| := abs_mul _ _
        _ ≤ |a| * 1 := by gcongr; exact abs_sin_le_one _
        _ = |a| := mul_one _
    linarith
  · linarith [abs_nonneg a]

omit hb hab in
theorem hf_symm (ψ : ℝ) : hf a b (π / 2 - ψ) = hf a b ψ := by
  unfold hf wf
  rw [show 2 * (π / 2 - ψ) = π - 2 * ψ by ring, sin_pi_sub]

theorem Gf_hasDerivAt (x : ℝ) : HasDerivAt (Gf a b) (hf a b x) x :=
  integral_hasDerivAt_right ((hf_continuous hb hab).intervalIntegrable _ _)
    ((hf_continuous hb hab).stronglyMeasurableAtFilter _ _) (hf_continuous hb hab).continuousAt

theorem Gf_continuous : Continuous (Gf a b) :=
  continuous_iff_continuousAt.2 fun x => (Gf_hasDerivAt hb hab x).continuousAt

theorem Gf_sub (x y : ℝ) : Gf a b y - Gf a b x = ∫ ψ in x..y, hf a b ψ := by
  unfold Gf
  exact integral_interval_sub_left ((hf_continuous hb hab).intervalIntegrable _ _)
    ((hf_continuous hb hab).intervalIntegrable _ _)

theorem Gf_strictMono : StrictMono (Gf a b) := by
  intro x y hxy
  have := Gf_sub hb hab x y
  have hpos : 0 < ∫ ψ in x..y, hf a b ψ :=
    intervalIntegral_pos_of_pos_on ((hf_continuous hb hab).intervalIntegrable _ _)
      (fun ψ _ => hf_pos hb hab ψ) hxy
  linarith

omit hb hab in
theorem Gf_zero : Gf a b 0 = 0 := by simp [Gf]

theorem Gf_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 / (|a| + b + mlow a b) * x ≤ Gf a b x := by
  unfold Gf
  have := integral_mono_on hx (intervalIntegrable_const (μ := volume) (c := 1 / (|a| + b + mlow a b)))
    ((hf_continuous hb hab).intervalIntegrable 0 x) (fun ψ _ => hf_ge hb hab ψ)
  simpa [mul_comm] using this

theorem Gf_le_of_nonpos {x : ℝ} (hx : x ≤ 0) : Gf a b x ≤ 1 / (|a| + b + mlow a b) * x := by
  have h := Gf_sub hb hab x 0
  rw [Gf_zero] at h
  have := integral_mono_on hx (intervalIntegrable_const (μ := volume) (c := 1 / (|a| + b + mlow a b)))
    ((hf_continuous hb hab).intervalIntegrable x 0) (fun ψ _ => hf_ge hb hab ψ)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith

theorem Gf_surjective : Function.Surjective (Gf a b) := by
  intro y
  have hc : 0 < 1 / (|a| + b + mlow a b) := by
    have := mlow_pos hb hab; positivity
  set c := 1 / (|a| + b + mlow a b)
  rcases le_total 0 y with hy | hy
  · have h1 := Gf_ge_of_nonneg hb hab (x := y / c) (div_nonneg hy hc.le)
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (div_nonneg hy hc.le)
      (Gf_continuous hb hab).continuousOn ⟨by rw [Gf_zero]; exact hy, h1⟩
    exact ⟨x, hx⟩
  · have h1 := Gf_le_of_nonpos hb hab (x := y / c) (div_nonpos_of_nonpos_of_nonneg hy hc.le)
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (div_nonpos_of_nonpos_of_nonneg hy hc.le)
      (Gf_continuous hb hab).continuousOn ⟨h1, by rw [Gf_zero]; exact hy⟩
    exact ⟨x, hx⟩

theorem Gf_phi (t : ℝ) : Gf a b (phi a b t) = t :=
  Function.invFun_eq (Gf_surjective hb hab t)

theorem phi_Gf (x : ℝ) : phi a b (Gf a b x) = x :=
  Function.leftInverse_invFun (Gf_strictMono hb hab).injective x

theorem phi_strictMono : StrictMono (phi a b) := by
  intro x y hxy
  rw [← (Gf_strictMono hb hab).lt_iff_lt, Gf_phi hb hab, Gf_phi hb hab]
  exact hxy

theorem phi_continuous : Continuous (phi a b) := by
  have : phi a b = ⇑((Gf_strictMono hb hab).orderIsoOfSurjective _ (Gf_surjective hb hab)).symm := by
    funext t
    apply (Gf_strictMono hb hab).injective
    rw [Gf_phi hb hab]
    exact ((Gf_strictMono hb hab).orderIsoOfSurjective_self_symm_apply _ (Gf_surjective hb hab) t).symm
  rw [this]
  exact OrderIso.continuous _

theorem phi_hasDerivAt (t : ℝ) : HasDerivAt (phi a b) (max (wf a b (phi a b t)) (mlow a b)) t := by
  have h := (Gf_hasDerivAt hb hab (phi a b t)).of_local_left_inverse
    (phi_continuous hb hab).continuousAt (hf_pos hb hab _).ne'
    (Eventually.of_forall (Gf_phi hb hab))
  unfold hf at h
  simpa using h

theorem phi_zero : phi a b 0 = 0 := by
  have := phi_Gf hb hab 0
  rwa [Gf_zero] at this

theorem phi_Tstar : phi a b (Tstar a b) = π / 2 := phi_Gf hb hab _

theorem phi_mem {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) : phi a b t ∈ Icc 0 (π / 2) := by
  constructor
  · rw [← phi_zero hb hab]; exact (phi_strictMono hb hab).monotone ht.1
  · rw [← phi_Tstar hb hab]; exact (phi_strictMono hb hab).monotone ht.2

theorem Tstar_pos : 0 < Tstar a b := by
  have := Gf_strictMono hb hab (show (0 : ℝ) < π / 2 by positivity)
  rwa [Gf_zero] at this

theorem Gf_symm (x : ℝ) : Gf a b (π / 2 - x) = Tstar a b - Gf a b x := by
  rw [Tstar, Gf_sub hb hab x (π / 2)]
  have := integral_comp_sub_left (fun ψ => hf a b ψ) (a := x) (b := π / 2) (π / 2)
  simp only [hf_symm, sub_self] at this
  rw [this]; rfl

/-- The key consequence of the symmetry `w(π/2 - ψ) = w(ψ)`: if `s + t < T*`, then
`ϕ(s) + ϕ(t) < π/2`. -/
theorem phi_add_lt {s t : ℝ} (hst : s + t < Tstar a b) : phi a b s + phi a b t < π / 2 := by
  have : phi a b s < π / 2 - phi a b t := by
    rw [← (Gf_strictMono hb hab).lt_iff_lt, Gf_symm hb hab, Gf_phi hb hab, Gf_phi hb hab]
    linarith
  linarith

theorem phi_hasDerivAt' {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) :
    HasDerivAt (phi a b) (wf a b (phi a b t)) t := by
  have := phi_hasDerivAt hb hab t
  rwa [max_wf_eq (phi_mem hb hab ht)] at this

theorem wfphi_hasDerivAt {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) :
    HasDerivAt (fun t => wf a b (phi a b t))
      (a * (cos (2 * phi a b t) * (2 * wf a b (phi a b t)))) t :=
  (((phi_hasDerivAt' hb hab ht).const_mul 2).sin.const_mul a).const_add b

omit hb hab in
private theorem alg_p (a b φ r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = b + a * sin (2 * φ)) :
    -a * (cos φ / r) - b * (sin φ / r) =
      ((-sin φ * (b + a * sin (2 * φ))) * r -
        cos φ * (a * (cos (2 * φ) * (2 * (b + a * sin (2 * φ)))) / (2 * r))) / r ^ 2 := by
  rw [← hr2]
  field_simp
  rw [cos_two_mul, sin_two_mul] at *
  have := sin_sq_add_cos_sq φ
  linear_combination sin φ * hr2 + 2 * a * cos φ * this

omit hb hab in
private theorem alg_q (a b φ r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = b + a * sin (2 * φ)) :
    b * (cos φ / r) + a * (sin φ / r) =
      ((cos φ * (b + a * sin (2 * φ))) * r -
        sin φ * (a * (cos (2 * φ) * (2 * (b + a * sin (2 * φ)))) / (2 * r))) / r ^ 2 := by
  rw [← hr2]
  field_simp
  rw [cos_two_mul, sin_two_mul] at *
  linear_combination (-cos φ) * hr2

/-- `p' = -a p - b q` on `[0, T*]`. -/
theorem pw_hasDerivAt {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) :
    HasDerivAt (pw a b) (-a * pw a b t - b * qw a b t) t := by
  have hWpos := wf_pos hb hab (phi_mem hb hab ht)
  have hp := (phi_hasDerivAt' hb hab ht).cos.div
    ((wfphi_hasDerivAt hb hab ht).sqrt hWpos.ne') (Real.sqrt_pos.2 hWpos).ne'
  exact hp.congr_deriv (alg_p a b _ _ (Real.sqrt_pos.2 hWpos) (Real.sq_sqrt hWpos.le)).symm

/-- `q' = b p + a q` on `[0, T*]`. -/
theorem qw_hasDerivAt {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) :
    HasDerivAt (qw a b) (b * pw a b t + a * qw a b t) t := by
  have hWpos := wf_pos hb hab (phi_mem hb hab ht)
  have hp := (phi_hasDerivAt' hb hab ht).sin.div
    ((wfphi_hasDerivAt hb hab ht).sqrt hWpos.ne') (Real.sqrt_pos.2 hWpos).ne'
  exact hp.congr_deriv (alg_q a b _ _ (Real.sqrt_pos.2 hWpos) (Real.sq_sqrt hWpos.le)).symm

theorem pw_continuousOn : ContinuousOn (pw a b) (Icc 0 (Tstar a b)) :=
  fun _ ht => (pw_hasDerivAt hb hab ht).continuousAt.continuousWithinAt

theorem qw_continuousOn : ContinuousOn (qw a b) (Icc 0 (Tstar a b)) :=
  fun _ ht => (qw_hasDerivAt hb hab ht).continuousAt.continuousWithinAt

theorem phi_lt_of_lt {t : ℝ} (ht : t < Tstar a b) : phi a b t < π / 2 := by
  rw [← phi_Tstar hb hab]; exact phi_strictMono hb hab ht

theorem phi_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < phi a b t := by
  rw [← phi_zero hb hab]; exact phi_strictMono hb hab ht

theorem pw_nonneg {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) : 0 ≤ pw a b t := by
  have h := phi_mem hb hab ht
  exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩) (Real.sqrt_nonneg _)

theorem qw_nonneg {t : ℝ} (ht : t ∈ Icc 0 (Tstar a b)) : 0 ≤ qw a b t := by
  have h := phi_mem hb hab ht
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos]))
    (Real.sqrt_nonneg _)

theorem pw_pos {t : ℝ} (ht : t ∈ Ico 0 (Tstar a b)) : 0 < pw a b t := by
  have h := phi_mem hb hab (Ico_subset_Icc_self ht)
  have hW := wf_pos hb hab h
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], phi_lt_of_lt hb hab ht.2⟩)
    (Real.sqrt_pos.2 hW)

theorem qw_pos {t : ℝ} (ht : t ∈ Ioc 0 (Tstar a b)) : 0 < qw a b t := by
  have h := phi_mem hb hab (Ioc_subset_Icc_self ht)
  have hW := wf_pos hb hab h
  exact div_pos (sin_pos_of_pos_of_lt_pi (phi_pos_of_pos hb hab ht.1) (by linarith [h.2, pi_pos]))
    (Real.sqrt_pos.2 hW)

theorem qw_zero : qw a b 0 = 0 := by simp [qw, phi_zero hb hab]

/-- `p(s) p(t) - q(s) q(t) > 0` when `s, t ≥ 0` and `s + t < T*`. -/
theorem cross_pos {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < Tstar a b) :
    0 < pw a b s * pw a b t - qw a b s * qw a b t := by
  have hs' : s ∈ Icc 0 (Tstar a b) := ⟨hs, by linarith⟩
  have ht' : t ∈ Icc 0 (Tstar a b) := ⟨ht, by linarith⟩
  have h1 := phi_mem hb hab hs'
  have h2 := phi_mem hb hab ht'
  have hW1 := Real.sqrt_pos.2 (wf_pos hb hab h1)
  have hW2 := Real.sqrt_pos.2 (wf_pos hb hab h2)
  have hsum := phi_add_lt hb hab hst
  have : pw a b s * pw a b t - qw a b s * qw a b t =
      cos (phi a b s + phi a b t) / (√(wf a b (phi a b s)) * √(wf a b (phi a b t))) := by
    unfold pw qw
    rw [cos_add]
    field_simp
  rw [this]
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [h1.1, h2.1, pi_pos], hsum⟩) (mul_pos hW1 hW2)

omit hb hab in
theorem shift_ac {f f' : ℝ → ℝ} (hf : ∀ s ∈ Icc 0 (Tstar a b), HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Icc 0 (Tstar a b))) {α β : ℝ} (hαβ : α ≤ β)
    (hT : β - α ≤ Tstar a b) :
    AbsolutelyContinuousOnInterval (fun t => f (t - α)) α β ∧
      AbsolutelyContinuousOnInterval (fun t => f (β - t)) α β := by
  have hm1 : ∀ x ∈ Icc α β, x - α ∈ Icc 0 (Tstar a b) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm2 : ∀ x ∈ Icc α β, β - x ∈ Icc 0 (Tstar a b) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  constructor
  · refine ac_of_hasDerivAt hαβ (f' := fun t => f' (t - α))
      (fun x hx => (hf _ (hm1 x hx)).comp_sub_const x α) ?_
    exact hf'.comp (continuousOn_id.sub continuousOn_const) hm1
  · refine ac_of_hasDerivAt hαβ (f' := fun t => -f' (β - t))
      (fun x hx => (hf _ (hm2 x hx)).comp_const_sub β x) ?_
    exact (hf'.comp (continuousOn_const.sub continuousOn_id) hm2).neg

theorem pw_shift_ac {α β : ℝ} (hαβ : α ≤ β) (hT : β - α ≤ Tstar a b) :
    AbsolutelyContinuousOnInterval (fun t => pw a b (t - α)) α β ∧
      AbsolutelyContinuousOnInterval (fun t => pw a b (β - t)) α β :=
  shift_ac (fun _ hs => pw_hasDerivAt hb hab hs)
    (((pw_continuousOn hb hab).const_smul (-a)).sub ((qw_continuousOn hb hab).const_smul b))
    hαβ hT

theorem qw_shift_ac {α β : ℝ} (hαβ : α ≤ β) (hT : β - α ≤ Tstar a b) :
    AbsolutelyContinuousOnInterval (fun t => qw a b (t - α)) α β ∧
      AbsolutelyContinuousOnInterval (fun t => qw a b (β - t)) α β :=
  shift_ac (fun _ hs => qw_hasDerivAt hb hab hs)
    (((pw_continuousOn hb hab).const_smul b).add ((qw_continuousOn hb hab).const_smul a))
    hαβ hT

/-- The derivative of the forward weighted difference `p(t - α) U - q(t - α) V`. -/
theorem fwd_hasDerivAt {α t : ℝ} {U V : ℝ → ℝ} (ht : t - α ∈ Icc 0 (Tstar a b))
    (hU : DifferentiableAt ℝ U t) (hV : DifferentiableAt ℝ V t) :
    HasDerivAt (fun t => pw a b (t - α) * U t - qw a b (t - α) * V t)
      (pw a b (t - α) * (deriv U t - a * U t - b * V t) +
        qw a b (t - α) * (-deriv V t - a * V t - b * U t)) t := by
  have hp := (pw_hasDerivAt hb hab ht).comp_sub_const t α
  have hq := (qw_hasDerivAt hb hab ht).comp_sub_const t α
  exact ((hp.mul hU.hasDerivAt).sub (hq.mul hV.hasDerivAt)).congr_deriv (by ring)

/-- The derivative of the backward weighted difference `p(β - t) V - q(β - t) U`. -/
theorem bwd_hasDerivAt {β t : ℝ} {U V : ℝ → ℝ} (ht : β - t ∈ Icc 0 (Tstar a b))
    (hU : DifferentiableAt ℝ U t) (hV : DifferentiableAt ℝ V t) :
    HasDerivAt (fun t => pw a b (β - t) * V t - qw a b (β - t) * U t)
      (pw a b (β - t) * (deriv V t + a * V t + b * U t) +
        qw a b (β - t) * (a * U t + b * V t - deriv U t)) t := by
  have hp := (pw_hasDerivAt hb hab ht).comp_const_sub β t
  have hq := (qw_hasDerivAt hb hab ht).comp_const_sub β t
  exact ((hp.mul hV.hasDerivAt).sub (hq.mul hU.hasDerivAt)).congr_deriv (by ring)

section pair

variable {α β : ℝ} {U V : ℝ → ℝ} (hαβ : α ≤ β) (hU : AbsolutelyContinuousOnInterval U α β)
  (hV : AbsolutelyContinuousOnInterval V α β) (hnn : ∀ t ∈ Icc α β, 0 ≤ U t ∧ 0 ≤ V t)
  (hU0 : U α = 0) (hVT : V β = 0)
  (hdU : ∀ᵐ t ∂volume, t ∈ Ioo α β → deriv U t ≤ a * U t + b * V t)
  (hdV : ∀ᵐ t ∂volume, t ∈ Ioo α β → -deriv V t ≤ a * V t + b * U t)
include hαβ hU hV hnn hU0 hVT hdU hdV

/-- The forward weight: `p(t - α) U(t) = q(t - α) V(t)` on `[α, β]` when `β - α ≤ T*`. -/
theorem fwd_eq (hT : β - α ≤ Tstar a b) :
    ∀ t ∈ Icc α β, pw a b (t - α) * U t - qw a b (t - α) * V t = 0 := by
  have hFac : AbsolutelyContinuousOnInterval
      (fun t => pw a b (t - α) * U t - qw a b (t - α) * V t) α β :=
    ((pw_shift_ac hb hab hαβ hT).1.fun_mul hU).sub ((qw_shift_ac hb hab hαβ hT).1.fun_mul hV)
  have hmem : ∀ t ∈ Ioo α β, t ∈ uIcc α β := fun t ht => by
    rw [uIcc_of_le hαβ]; exact Ioo_subset_Icc_self ht
  have hFd : ∀ᵐ t ∂volume, t ∈ Ioo α β →
      deriv (fun t => pw a b (t - α) * U t - qw a b (t - α) * V t) t ≤ 0 := by
    filter_upwards [hU.ae_differentiableAt, hV.ae_differentiableAt, hdU, hdV]
      with t h1 h2 h3 h4 ht
    have hts : t - α ∈ Icc 0 (Tstar a b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [(fwd_hasDerivAt hb hab hts (h1 (hmem t ht)) (h2 (hmem t ht))).deriv]
    have e1 := mul_nonpos_of_nonneg_of_nonpos (pw_nonneg hb hab hts)
      (show deriv U t - a * U t - b * V t ≤ 0 by linarith [h3 ht])
    have e2 := mul_nonpos_of_nonneg_of_nonpos (qw_nonneg hb hab hts)
      (show -deriv V t - a * V t - b * U t ≤ 0 by linarith [h4 ht])
    linarith
  have hanti := ac_antitone hFac hFd
  intro t ht
  have h1 := hanti α ⟨le_rfl, hαβ⟩ t ht ht.1
  have h2 := hanti t ht β ⟨hαβ, le_rfl⟩ ht.2
  have hα : pw a b (α - α) * U α - qw a b (α - α) * V α = 0 := by
    simp [hU0, qw_zero hb hab]
  have hβ : 0 ≤ pw a b (β - α) * U β - qw a b (β - α) * V β := by
    rw [hVT, mul_zero, sub_zero]
    exact mul_nonneg (pw_nonneg hb hab ⟨by linarith, hT⟩) (hnn β ⟨hαβ, le_rfl⟩).1
  linarith

/-- The backward weight: `p(β - t) V(t) = q(β - t) U(t)` on `[α, β]` when `β - α ≤ T*`. -/
theorem bwd_eq (hT : β - α ≤ Tstar a b) :
    ∀ t ∈ Icc α β, pw a b (β - t) * V t - qw a b (β - t) * U t = 0 := by
  have hGac : AbsolutelyContinuousOnInterval
      (fun t => pw a b (β - t) * V t - qw a b (β - t) * U t) α β :=
    ((pw_shift_ac hb hab hαβ hT).2.fun_mul hV).sub ((qw_shift_ac hb hab hαβ hT).2.fun_mul hU)
  have hmem : ∀ t ∈ Ioo α β, t ∈ uIcc α β := fun t ht => by
    rw [uIcc_of_le hαβ]; exact Ioo_subset_Icc_self ht
  have hGd : ∀ᵐ t ∂volume, t ∈ Ioo α β →
      0 ≤ deriv (fun t => pw a b (β - t) * V t - qw a b (β - t) * U t) t := by
    filter_upwards [hU.ae_differentiableAt, hV.ae_differentiableAt, hdU, hdV]
      with t h1 h2 h3 h4 ht
    have hts : β - t ∈ Icc 0 (Tstar a b) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [(bwd_hasDerivAt hb hab hts (h1 (hmem t ht)) (h2 (hmem t ht))).deriv]
    have e1 := mul_nonneg (pw_nonneg hb hab hts)
      (show 0 ≤ deriv V t + a * V t + b * U t by linarith [h4 ht])
    have e2 := mul_nonneg (qw_nonneg hb hab hts)
      (show 0 ≤ a * U t + b * V t - deriv U t by linarith [h3 ht])
    linarith
  have hmono := ac_monotone hGac hGd
  intro t ht
  have h1 := hmono α ⟨le_rfl, hαβ⟩ t ht ht.1
  have h2 := hmono t ht β ⟨hαβ, le_rfl⟩ ht.2
  have hβ : pw a b (β - β) * V β - qw a b (β - β) * U β = 0 := by
    simp [hVT, qw_zero hb hab]
  have hα : 0 ≤ pw a b (β - α) * V α - qw a b (β - α) * U α := by
    rw [hU0, mul_zero, sub_zero]
    exact mul_nonneg (pw_nonneg hb hab ⟨by linarith, hT⟩) (hnn α ⟨le_rfl, hαβ⟩).2
  linarith

/-- **Lemma 7.4.1**, strict case, on an interval `[α, β]` of length `< T*`. -/
theorem pair_zero (hT : β - α < Tstar a b) : ∀ t ∈ Icc α β, U t = 0 ∧ V t = 0 := by
  intro t ht
  have E1 := fwd_eq hb hab hαβ hU hV hnn hU0 hVT hdU hdV hT.le t ht
  have E2 := bwd_eq hb hab hαβ hU hV hnn hU0 hVT hdU hdV hT.le t ht
  have hc := cross_pos hb hab (s := t - α) (t := β - t) (by linarith [ht.1]) (by linarith [ht.2])
    (by linarith)
  have hU' : U t * (pw a b (t - α) * pw a b (β - t) - qw a b (t - α) * qw a b (β - t)) = 0 := by
    linear_combination pw a b (β - t) * E1 + qw a b (t - α) * E2
  have hV' : V t * (pw a b (t - α) * pw a b (β - t) - qw a b (t - α) * qw a b (β - t)) = 0 := by
    linear_combination qw a b (β - t) * E1 + pw a b (t - α) * E2
  exact ⟨(mul_eq_zero.1 hU').resolve_right hc.ne', (mul_eq_zero.1 hV').resolve_right hc.ne'⟩

end pair

omit hb hab in
/-- `T*` is the printed integral `∫_0^{π/2} dϕ / (b + a sin 2ϕ)`. -/
theorem Tstar_eq : Tstar a b = ∫ ϕ in (0 : ℝ)..(π / 2), 1 / (b + a * sin (2 * ϕ)) := by
  unfold Tstar Gf
  refine integral_congr fun ψ hψ => ?_
  rw [uIcc_of_le (by positivity)] at hψ
  simp only [hf]
  rw [max_wf_eq hψ]
  rfl

end weights

/-! ## Lemma 7.4.1 -/

/-- **Lemma 7.4.1** (quarter-turn comparison), main part. -/
theorem quarterTurn_zero (a b T : ℝ) (U V : ℝ → ℝ) (hb : 0 < b) (hT0 : 0 ≤ T)
    (hU : AbsolutelyContinuousOnInterval U 0 T) (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ U t ∧ 0 ≤ V t) (hU0 : U 0 = 0) (hVT : V T = 0)
    (hdU : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv U t ≤ a * U t + b * V t)
    (hdV : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → -deriv V t ≤ a * V t + b * U t)
    (hT : a + b ≤ 0 ∨ T < ∫ ϕ in (0 : ℝ)..(π / 2), 1 / (b + a * sin (2 * ϕ))) :
    ∀ t ∈ Icc 0 T, U t = 0 ∧ V t = 0 := by
  rcases le_or_gt (a + b) 0 with hab | hab
  · -- `T* = ∞`: the constant weights `p = q = 1` suffice.
    have hmem : ∀ t ∈ Ioo 0 T, t ∈ uIcc 0 T := fun t ht => by
      rw [uIcc_of_le hT0]; exact Ioo_subset_Icc_self ht
    have hD : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv (fun t => U t - V t) t ≤ 0 := by
      filter_upwards [hU.ae_differentiableAt, hV.ae_differentiableAt, hdU, hdV]
        with t h1 h2 h3 h4 ht
      rw [deriv_fun_sub (h1 (hmem t ht)) (h2 (hmem t ht))]
      have h5 := hnn t (Ioo_subset_Icc_self ht)
      have : (a + b) * (U t + V t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hab (by linarith)
      linarith [h3 ht, h4 ht]
    have hanti := ac_antitone (hU.sub hV) hD
    have hUV : ∀ t ∈ Icc 0 T, U t = V t := by
      intro t ht
      have h1 := hanti 0 ⟨le_rfl, hT0⟩ t ht ht.1
      have h2 := hanti t ht T ⟨hT0, le_rfl⟩ ht.2
      have h3 := hnn 0 ⟨le_rfl, hT0⟩
      have h4 := hnn T ⟨hT0, le_rfl⟩
      simp only [Pi.sub_apply] at h1 h2
      linarith
    have hDU : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv U t ≤ 0 := by
      filter_upwards [hdU] with t h3 ht
      have h5 := hnn t (Ioo_subset_Icc_self ht)
      have : (a + b) * U t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hab h5.1
      rw [← hUV t (Ioo_subset_Icc_self ht)] at h3
      linarith [h3 ht]
    intro t ht
    have h1 := ac_antitone hU hDU 0 ⟨le_rfl, hT0⟩ t ht ht.1
    have h2 := (hnn t ht).1
    have hU' : U t = 0 := by linarith
    exact ⟨hU', (hUV t ht) ▸ hU'⟩
  · have hT' : T - 0 < Tstar a b := by
      rw [sub_zero, Tstar_eq]
      rcases hT with h | h
      · linarith
      · exact h
    exact pair_zero hb hab hT0 hU hV hnn hU0 hVT hdU hdV hT'

/-- **Lemma 7.4.1** (quarter-turn comparison), equality case `T = T*`. -/
theorem quarterTurn_eq (a b T : ℝ) (U V : ℝ → ℝ) (hb : 0 < b) (hT0 : 0 ≤ T)
    (hU : AbsolutelyContinuousOnInterval U 0 T) (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ U t ∧ 0 ≤ V t) (hU0 : U 0 = 0) (hVT : V T = 0)
    (hdU : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv U t ≤ a * U t + b * V t)
    (hdV : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → -deriv V t ≤ a * V t + b * U t)
    (hab : 0 < a + b) (hT : T = ∫ ϕ in (0 : ℝ)..(π / 2), 1 / (b + a * sin (2 * ϕ)))
    (hne : ∃ t ∈ Icc 0 T, U t ≠ 0 ∨ V t ≠ 0) :
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      deriv U t = a * U t + b * V t ∧ -deriv V t = a * V t + b * U t) ∧
    ∀ t ∈ Ioo 0 T, 0 < U t ∧ 0 < V t := by
  have hTs : T = Tstar a b := by rw [Tstar_eq]; exact hT
  have E := fwd_eq hb hab hT0 hU hV hnn hU0 hVT hdU hdV (by rw [sub_zero, hTs])
  simp only [sub_zero] at E
  have hmem : ∀ t ∈ Ioo 0 T, t ∈ uIcc 0 T := fun t ht => by
    rw [uIcc_of_le hT0]; exact Ioo_subset_Icc_self ht
  have hp : ∀ t ∈ Ioo 0 T, 0 < pw a b t := fun t ht =>
    pw_pos hb hab ⟨ht.1.le, hTs ▸ ht.2⟩
  have hq : ∀ t ∈ Ioo 0 T, 0 < qw a b t := fun t ht =>
    qw_pos hb hab ⟨ht.1, (hTs ▸ ht.2).le⟩
  constructor
  · filter_upwards [hU.ae_differentiableAt, hV.ae_differentiableAt, hdU, hdV]
      with t h1 h2 h3 h4 ht
    have hts : t - 0 ∈ Icc 0 (Tstar a b) := by
      rw [sub_zero]; exact ⟨ht.1.le, (hTs ▸ ht.2).le⟩
    have hD := fwd_hasDerivAt hb hab hts (h1 (hmem t ht)) (h2 (hmem t ht))
    simp only [sub_zero] at hD
    have hD0 : HasDerivAt (fun t => pw a b t * U t - qw a b t * V t) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact E s (Ioo_subset_Icc_self hs)
    have hsum := hD.unique hD0
    have e1 := mul_nonpos_of_nonneg_of_nonpos (hp t ht).le
      (show deriv U t - a * U t - b * V t ≤ 0 by linarith [h3 ht])
    have e2 := mul_nonpos_of_nonneg_of_nonpos (hq t ht).le
      (show -deriv V t - a * V t - b * U t ≤ 0 by linarith [h4 ht])
    have f1 : pw a b t * (deriv U t - a * U t - b * V t) = 0 := by linarith
    have f2 : qw a b t * (-deriv V t - a * V t - b * U t) = 0 := by linarith
    have g1 := (mul_eq_zero.1 f1).resolve_left (hp t ht).ne'
    have g2 := (mul_eq_zero.1 f2).resolve_left (hq t ht).ne'
    constructor <;> linarith
  · intro t0 ht0
    by_contra hcon
    have hE := E t0 (Ioo_subset_Icc_self ht0)
    have hn := hnn t0 (Ioo_subset_Icc_self ht0)
    have hz : U t0 = 0 ∧ V t0 = 0 := by
      by_cases hU' : U t0 = 0
      · refine ⟨hU', ?_⟩
        rw [hU', mul_zero, zero_sub, neg_eq_zero] at hE
        exact (mul_eq_zero.1 hE).resolve_left (hq t0 ht0).ne'
      · have hUp : 0 < U t0 := lt_of_le_of_ne hn.1 (Ne.symm hU')
        have hV' : V t0 = 0 := le_antisymm (not_lt.1 fun h => hcon ⟨hUp, h⟩) hn.2
        rw [hV', mul_zero, sub_zero] at hE
        exact absurd ((mul_eq_zero.1 hE).resolve_left (hp t0 ht0).ne') hU'
    have hsub1 : uIcc 0 t0 ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht0.1.le, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl ht0.2.le
    have hsub2 : uIcc t0 T ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht0.2.le, uIcc_of_le hT0]; exact Icc_subset_Icc ht0.1.le le_rfl
    have Z1 := pair_zero hb hab ht0.1.le (hU.mono hsub1) (hV.mono hsub1)
      (fun t ht => hnn t ⟨ht.1, ht.2.trans ht0.2.le⟩) hU0 hz.2
      (by filter_upwards [hdU] with t h ht; exact h ⟨ht.1, ht.2.trans ht0.2⟩)
      (by filter_upwards [hdV] with t h ht; exact h ⟨ht.1, ht.2.trans ht0.2⟩)
      (by rw [sub_zero, ← hTs]; exact ht0.2)
    have Z2 := pair_zero hb hab ht0.2.le (hU.mono hsub2) (hV.mono hsub2)
      (fun t ht => hnn t ⟨ht0.1.le.trans ht.1, ht.2⟩) hz.1 hVT
      (by filter_upwards [hdU] with t h ht; exact h ⟨ht0.1.trans ht.1, ht.2⟩)
      (by filter_upwards [hdV] with t h ht; exact h ⟨ht0.1.trans ht.1, ht.2⟩)
      (by rw [← hTs]; linarith [ht0.1])
    obtain ⟨t, ht, hne⟩ := hne
    rcases le_total t t0 with h | h
    · have := Z1 t ⟨ht.1, h⟩; tauto
    · have := Z2 t ⟨h, ht.2⟩; tauto

end AngledSofa.Acute.ODE
