import SofaProof.Acute.BalCrit

/-!
# The squares of Lemma 8.3.3 and Theorem 9.6.2 (real analysis)

This file proves the one-dimensional identities behind the sum of squares (9.4) of
Theorem 9.6.2, for Lipschitz functions on `ℝ` with derivatives `deriv`:

* **(8.8)** (`integral_E_gen`, `integral_E_singR`, `integral_E_singL`): if `D'' + D = 0` and
  `g = D'/D`, then `p'² − p² = (p' − g p)² + (g p²)'`. We integrate it on an interval where `D`
  does not vanish, and also up to a simple zero of `D` at which `p` vanishes ("If `p` vanishes
  at a zero of `D`, the boundary term there is zero"). Here `D = sin(c − t)`
  (`g = −cot(c − t)`) or `D = sin(t − c)` (`g = cot(t − c)`).
* **(8.7)** in the `β` frame (`integral_core_eq`): with `w = (y v_α − x v_β)/s` and
  `z_β = w · v_β = (c y − x)/s`, `y'² − y² + w × w' = (y' − z_β)² + (y z_β)'`.
* **Theorem 9.6.2 at the split `m = φ`** (`sosS_eq`): the quadratic expression `sosS` of the
  proof of Theorem 9.6.2 equals the sum of the squares of (9.4) plus the height term
  `Σ = s w₂(φ)²/(sin φ sin(θ − φ))`, under the end conditions (9.3).
-/

noncomputable section

namespace AngledSofa.Acute.Conc96.Sq

open Real Set MeasureTheory Filter Topology
open scoped Interval

variable {p : ℝ → ℝ} {L : NNReal}

/-! ## Elementary facts -/

theorem abs_deriv_le (hp : LipschitzWith L p) (t : ℝ) : |deriv p t| ≤ L := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) hp
  rwa [Real.norm_eq_abs] at this

theorem intervalIntegrable_deriv (hp : LipschitzWith L p) (a b : ℝ) :
    IntervalIntegrable (deriv p) volume a b :=
  Sofa.intervalIntegrable_of_bdd (measurable_deriv p) (abs_deriv_le hp) a b

theorem intervalIntegrable_deriv_sq (hp : LipschitzWith L p) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv p t ^ 2) volume a b := by
  refine Sofa.intervalIntegrable_of_bdd ((measurable_deriv p).pow_const 2) (C := (L : ℝ) ^ 2)
    (fun t => ?_) a b
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_le hp t) 2

theorem intervalIntegrable_E (hp : LipschitzWith L p) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv p t ^ 2 - p t ^ 2) volume a b :=
  (intervalIntegrable_deriv_sq hp a b).sub ((hp.continuous.pow 2).intervalIntegrable a b)

theorem ac_of_lipschitz (hp : LipschitzWith L p) (a b : ℝ) :
    AbsolutelyContinuousOnInterval p a b :=
  (hp.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

/-- `g = cos(c − t)/sin(c − t) = −D'/D` for `D = sin(c − t)`. -/
def gR (c t : ℝ) : ℝ := cos (c - t) / sin (c - t)

/-- `g = cos(t − c)/sin(t − c) = D'/D` for `D = sin(t − c)`. -/
def gL (c t : ℝ) : ℝ := cos (t - c) / sin (t - c)

theorem hasDerivAt_gR {c t : ℝ} (h : sin (c - t) ≠ 0) :
    HasDerivAt (gR c) (1 * (1 + gR c t ^ 2)) t := by
  have hs := ((hasDerivAt_id t).const_sub c).sin
  have hc := ((hasDerivAt_id t).const_sub c).cos
  refine (hc.div hs h).congr_deriv ?_
  simp only [gR, id]
  field_simp
  ring

theorem hasDerivAt_gL {c t : ℝ} (h : sin (t - c) ≠ 0) :
    HasDerivAt (gL c) (-1 * (1 + gL c t ^ 2)) t := by
  have hs := ((hasDerivAt_id t).sub_const c).sin
  have hc := ((hasDerivAt_id t).sub_const c).cos
  refine (hc.div hs h).congr_deriv ?_
  simp only [gL, id]
  field_simp
  ring

/-! ## (8.8) on a regular interval -/

/-- **(8.8)**, integrated over `[a, b]`, for a smooth `g` with `g' = σ(1 + g²)`, `σ² = 1`. -/
theorem integral_E_gen (hp : LipschitzWith L p) {g : ℝ → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1) {a b : ℝ}
    (hab : a ≤ b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hgd : ∀ t ∈ Ioo a b, HasDerivAt g (σ * (1 + g t ^ 2)) t) :
    IntervalIntegrable (fun t => (deriv p t + σ * (p t * g t)) ^ 2) volume a b ∧
    ∫ t in a..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..b, (deriv p t + σ * (p t * g t)) ^ 2) -
        (σ * (g b * p b ^ 2) - σ * (g a * p a ^ 2)) := by
  have hpac := ac_of_lipschitz hp a b
  have hgac : AbsolutelyContinuousOnInterval g a b := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rwa [uIcc_of_le hab]
  set F : ℝ → ℝ := fun t => σ * (p t * p t * g t) with hF
  have hFac : AbsolutelyContinuousOnInterval F a b :=
    ((hpac.fun_mul hpac).fun_mul hgac).const_mul σ
  have hFTC := hFac.integral_deriv_eq_sub
  have iF := hFac.intervalIntegrable_deriv
  have iE := intervalIntegrable_E hp a b
  have hae : ∀ᵐ t, t ∈ Ι a b → (deriv p t + σ * (p t * g t)) ^ 2 =
      (deriv p t ^ 2 - p t ^ 2) + deriv F t := by
    filter_upwards [hp.ae_differentiableAt, (countable_singleton b).ae_notMem volume]
      with t hdt htb htI
    rw [uIoc_of_le hab] at htI
    have ht : t ∈ Ioo a b := ⟨htI.1, lt_of_le_of_ne htI.2 htb⟩
    have hd : HasDerivAt F (σ * ((deriv p t * p t + p t * deriv p t) * g t +
        p t * p t * (σ * (1 + g t ^ 2)))) t :=
      ((hdt.hasDerivAt.mul hdt.hasDerivAt).mul (hgd t ht)).const_mul σ
    rw [hd.deriv]
    linear_combination (-(p t ^ 2)) * hσ
  have iS : IntervalIntegrable (fun t => (deriv p t + σ * (p t * g t)) ^ 2) volume a b :=
    (iE.add iF).congr_ae (by
      rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with t ht h
      exact (h (by rwa [uIoc_of_le hab])).symm)
  refine ⟨iS, ?_⟩
  have hint : ∫ t in a..b, (deriv p t + σ * (p t * g t)) ^ 2 =
      ∫ t in a..b, ((deriv p t ^ 2 - p t ^ 2) + deriv F t) :=
    intervalIntegral.integral_congr_ae hae
  rw [hint, intervalIntegral.integral_add iE iF, hFTC]
  simp only [hF]
  ring

theorem contDiffOn_gR {c a b : ℝ} (h : ∀ t ∈ Icc a b, sin (c - t) ≠ 0) :
    ContDiffOn ℝ 1 (gR c) (Icc a b) := by
  unfold gR
  exact ContDiffOn.div (by fun_prop) (by fun_prop) h

theorem contDiffOn_gL {c a b : ℝ} (h : ∀ t ∈ Icc a b, sin (t - c) ≠ 0) :
    ContDiffOn ℝ 1 (gL c) (Icc a b) := by
  unfold gL
  exact ContDiffOn.div (by fun_prop) (by fun_prop) h

/-- **(8.8)** with `D = sin(c − t)` on `[a, b]`, `a ≤ b < c ≤ a + π`. -/
theorem integral_E_regR (hp : LipschitzWith L p) {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hca : c - a < π) :
    IntervalIntegrable (fun t => (deriv p t + p t * gR c t) ^ 2) volume a b ∧
    ∫ t in a..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..b, (deriv p t + p t * gR c t) ^ 2) + gR c a * p a ^ 2 - gR c b * p b ^ 2 := by
  have hsin : ∀ t ∈ Icc a b, sin (c - t) ≠ 0 := fun t ht =>
    (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])).ne'
  obtain ⟨h1, h2⟩ := integral_E_gen hp (σ := 1) (by norm_num) hab (contDiffOn_gR hsin)
    (fun t ht => hasDerivAt_gR (hsin t (Ioo_subset_Icc_self ht)))
  simp only [one_mul] at h1 h2
  exact ⟨h1, by rw [h2]; ring⟩

/-- **(8.8)** with `D = sin(t − c)` on `[a, b]`, `c < a ≤ b ≤ c + π`. -/
theorem integral_E_regL (hp : LipschitzWith L p) {a b c : ℝ} (hab : a ≤ b) (hca : c < a)
    (hbc : b - c < π) :
    IntervalIntegrable (fun t => (deriv p t - p t * gL c t) ^ 2) volume a b ∧
    ∫ t in a..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..b, (deriv p t - p t * gL c t) ^ 2) + gL c b * p b ^ 2 - gL c a * p a ^ 2 := by
  have hsin : ∀ t ∈ Icc a b, sin (t - c) ≠ 0 := fun t ht =>
    (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'
  obtain ⟨h1, h2⟩ := integral_E_gen hp (σ := -1) (by norm_num) hab (contDiffOn_gL hsin)
    (fun t ht => hasDerivAt_gL (hsin t (Ioo_subset_Icc_self ht)))
  have e : ∀ t, deriv p t + -1 * (p t * gL c t) = deriv p t - p t * gL c t := fun t => by ring
  simp only [e] at h1 h2
  exact ⟨h1, by rw [h2]; ring⟩

/-! ## (8.8) up to a zero of `D` -/

/-- Up to the zero `t = c` of `D = sin(c − t)`, where `p(c) = 0`. -/
theorem integral_E_singR (hp : LipschitzWith L p) {a c : ℝ} (hac : a < c) (hca : c - a ≤ π / 2)
    (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t + p t * gR c t) ^ 2) volume a c ∧
    ∫ t in a..c, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..c, (deriv p t + p t * gR c t) ^ 2) + gR c a * p a ^ 2 := by
  have hpi := pi_pos
  -- bounds near the zero
  have hpb : ∀ t, |p t| ≤ L * |c - t| := fun t => by
    have := hp.dist_le_mul t c
    rw [Real.dist_eq, Real.dist_eq, hpc, sub_zero, abs_sub_comm t c] at this
    exact this
  have hsinlb : ∀ t ∈ Ioo a c, 2 / π * (c - t) ≤ sin (c - t) := fun t ht =>
    mul_le_sin (by linarith [ht.2]) (by linarith [ht.1])
  have hpg : ∀ t ∈ Ioo a c, |p t * gR c t| ≤ L * (π / 2) := fun t ht => by
    have hd : 0 < c - t := by linarith [ht.2]
    have hs : 0 < sin (c - t) := lt_of_lt_of_le (by positivity) (hsinlb t ht)
    rw [gR, abs_mul, abs_div, abs_of_pos hs]
    have h1 := hpb t
    rw [abs_of_pos hd] at h1
    have h2 : |cos (c - t)| ≤ 1 := abs_cos_le_one _
    have h3 := hsinlb t ht
    rw [mul_div_assoc', div_le_iff₀ hs]
    calc |p t| * |cos (c - t)| ≤ L * (c - t) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = L * (π / 2) * (2 / π * (c - t)) := by field_simp
      _ ≤ L * (π / 2) * sin (c - t) := by gcongr
  have hpbd : ∀ t ∈ Ioo a c, |p t| ≤ L * (π / 2) := fun t ht => by
    have := hpb t
    rw [abs_of_pos (by linarith [ht.2] : (0:ℝ) < c - t)] at this
    calc |p t| ≤ L * (c - t) := this
      _ ≤ L * (π / 2) := by gcongr; linarith [ht.1]
  -- the derivative of `g p²` is bounded
  set G : ℝ → ℝ := fun t => 2 * (p t * gR c t) * deriv p t + (p t * gR c t) ^ 2 + p t ^ 2
    with hG
  have hGm : Measurable G := by
    have hpm := hp.continuous.measurable
    have hgm : Measurable (gR c) := by unfold gR; fun_prop
    have hdm := measurable_deriv p
    simp only [hG]
    fun_prop
  have hGb : ∀ t ∈ Ioc a c, ‖G t‖ ≤ 2 * (L * (π / 2)) * L + (L * (π / 2)) ^ 2 + (L * (π / 2)) ^ 2 := by
    intro t ht
    rcases ht.2.lt_or_eq with htc | rfl
    · have ht' : t ∈ Ioo a c := ⟨ht.1, htc⟩
      have e1 := hpg t ht'
      have e2 := abs_deriv_le hp t
      have e3 := hpbd t ht'
      rw [Real.norm_eq_abs]
      calc |G t| ≤ 2 * |p t * gR c t| * |deriv p t| + |p t * gR c t| ^ 2 + |p t| ^ 2 := by
            simp only [hG]
            refine (abs_add_le _ _).trans ?_
            refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
            · rw [abs_mul, abs_mul, abs_two]
            · rw [abs_pow]
            · rw [abs_pow]
        _ ≤ _ := by
            gcongr
    · rw [show G t = 0 by simp only [hG, hpc]; ring, norm_zero]
      positivity
  have iG : IntervalIntegrable G volume a c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac.le]
    refine Measure.integrableOn_of_bounded (M := 2 * (L * (π / 2)) * L + (L * (π / 2)) ^ 2 +
      (L * (π / 2)) ^ 2) (by simp) hGm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hGb t ht
  have iE := intervalIntegrable_E hp a c
  have hsq : ∀ t, (deriv p t + p t * gR c t) ^ 2 = (deriv p t ^ 2 - p t ^ 2) + G t := fun t => by
    simp only [hG]; ring
  have iS : IntervalIntegrable (fun t => (deriv p t + p t * gR c t) ^ 2) volume a c := by
    simp only [hsq]; exact iE.add iG
  refine ⟨iS, ?_⟩
  -- the limit `b ↑ c` of the regular identity
  set Φ : ℝ → ℝ := fun b => (∫ t in a..b, (deriv p t ^ 2 - p t ^ 2)) -
    (∫ t in a..b, (deriv p t + p t * gR c t) ^ 2) - gR c a * p a ^ 2 + gR c b * p b ^ 2 with hΦ
  have hΦ0 : ∀ b ∈ Ico a c, Φ b = 0 := fun b hb => by
    have := (integral_E_regR hp hb.1 hb.2 (by linarith)).2
    simp only [hΦ]; linarith
  have hcI : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a c →
      Tendsto (fun b => ∫ t in a..b, f t) (𝓝[<] c) (𝓝 (∫ t in a..c, f t)) := by
    intro f hf
    have hf' := (intervalIntegrable_iff_integrableOn_Icc_of_le hac.le).1 hf
    rw [← uIcc_of_le hac.le] at hf'
    have h1 := intervalIntegral.continuousOn_primitive_interval hf'
    rw [uIcc_of_le hac.le] at h1
    have h2 := (h1 c (right_mem_Icc.2 hac.le)).tendsto
    exact h2.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsLT hac) Ioo_subset_Icc_self))
  have hFlim : Tendsto (fun b => gR c b * p b ^ 2) (𝓝[<] c) (𝓝 0) := by
    have hlim : Tendsto (fun b => L * (L * (π / 2)) * (c - b)) (𝓝[<] c) (𝓝 0) := by
      have : Tendsto (fun b => L * (L * (π / 2)) * (c - b)) (𝓝 c) (𝓝 (L * (L * (π / 2)) * (c - c))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).tendsto c
      rw [sub_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT hac] with b hb
    rw [Real.norm_eq_abs, show gR c b * p b ^ 2 = p b * (p b * gR c b) by ring, abs_mul]
    have e1 := hpb b
    rw [abs_of_pos (by linarith [hb.2] : (0:ℝ) < c - b)] at e1
    calc |p b| * |p b * gR c b| ≤ L * (c - b) * (L * (π / 2)) :=
          mul_le_mul e1 (hpg b hb) (abs_nonneg _) (by have := hb.2; positivity)
      _ = L * (L * (π / 2)) * (c - b) := by ring
  have hlimΦ : Tendsto Φ (𝓝[<] c) (𝓝 (Φ c)) := by
    have := (((hcI iE).sub (hcI iS)).sub (tendsto_const_nhds (x := gR c a * p a ^ 2))).add hFlim
    simp only [hΦ, hpc]
    convert this using 2
    ring
  have hev : Φ =ᶠ[𝓝[<] c] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT hac] with b hb
    exact hΦ0 b ⟨hb.1.le, hb.2⟩
  have hΦc : Φ c = 0 := tendsto_nhds_unique hlimΦ (tendsto_const_nhds.congr' hev.symm)
  simp only [hΦ, hpc] at hΦc
  linarith

/-- Up to the zero `t = c` of `D = sin(t − c)`, where `p(c) = 0` (by reflection). -/
theorem integral_E_singL (hp : LipschitzWith L p) {b c : ℝ} (hcb : c < b) (hbc : b - c ≤ π / 2)
    (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t - p t * gL c t) ^ 2) volume c b ∧
    ∫ t in c..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in c..b, (deriv p t - p t * gL c t) ^ 2) + gL c b * p b ^ 2 := by
  set q : ℝ → ℝ := fun t => p (-t) with hq
  have hqL : LipschitzWith L q := by
    have := hp.comp (LipschitzWith.id.neg)
    simpa [Function.comp_def, mul_one] using this
  obtain ⟨h1, h2⟩ := integral_E_singR hqL (a := -b) (c := -c) (by linarith) (by linarith)
    (by simp [hq, hpc])
  have hdq : ∀ t, deriv q (-t) = -deriv p t := fun t => by
    rw [hq, deriv_comp_neg, neg_neg]
  have hgq : ∀ t, gR (-c) (-t) = gL c t := fun t => by
    simp only [gR, gL]; ring_nf
  have e1 : ∀ t, (fun s => deriv q s ^ 2 - q s ^ 2) (-t) = deriv p t ^ 2 - p t ^ 2 := fun t => by
    show deriv q (-t) ^ 2 - q (-t) ^ 2 = _
    rw [hdq]; simp only [hq, neg_neg]; ring
  have e2 : ∀ t, (fun s => (deriv q s + q s * gR (-c) s) ^ 2) (-t) =
      (deriv p t - p t * gL c t) ^ 2 := fun t => by
    show (deriv q (-t) + q (-t) * gR (-c) (-t)) ^ 2 = _
    rw [hdq, hgq]; simp only [hq, neg_neg]; ring
  have k1 := intervalIntegral.integral_comp_neg (a := c) (b := b)
    (fun s => deriv q s ^ 2 - q s ^ 2)
  have k2 := intervalIntegral.integral_comp_neg (a := c) (b := b)
    (fun s => (deriv q s + q s * gR (-c) s) ^ 2)
  simp only [e1, e2] at k1 k2
  refine ⟨?_, ?_⟩
  · have := h1.comp_mul_left (c := -1)
    simp only [neg_one_mul, div_neg, div_one, neg_neg] at this
    have e3 : (fun x => (deriv q (-x) + q (-x) * gR (-c) (-x)) ^ 2) =
        fun t => (deriv p t - p t * gL c t) ^ 2 := funext fun t => e2 t
    rw [e3] at this
    exact this.symm
  · rw [k1, k2, h2, hgq, hq]
    simp only [neg_neg]

/-! ## (8.7) in the `β` frame -/

/-- The core integrand `w × w'` for `w = (y v_α − x v_β)/s`:
`w × w' = (x² + y² − 2c x y + s (x y' − x' y))/s²`. -/
def W (θ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t ^ 2 + y t ^ 2 - 2 * cos θ * x t * y t + sin θ * (x t * deriv y t - deriv x t * y t)) /
    sin θ ^ 2

theorem intervalIntegrable_W {θ : ℝ} {x y : ℝ → ℝ} {Lx Ly : NNReal} (hx : LipschitzWith Lx x)
    (hy : LipschitzWith Ly y) (a b : ℝ) : IntervalIntegrable (W θ x y) volume a b := by
  have cx := hx.continuous
  have cy := hy.continuous
  have i1 : IntervalIntegrable (fun t => x t ^ 2 + y t ^ 2 - 2 * cos θ * x t * y t) volume a b :=
    (by fun_prop : Continuous fun t => x t ^ 2 + y t ^ 2 - 2 * cos θ * x t * y t).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun t => x t * deriv y t - deriv x t * y t) volume a b :=
    ((intervalIntegrable_deriv hy a b).continuousOn_mul cx.continuousOn).sub
      ((intervalIntegrable_deriv hx a b).mul_continuousOn cy.continuousOn)
  have := (i1.add (i2.const_mul (sin θ))).div_const (sin θ ^ 2)
  exact this

/-- **(8.7) in the `β` frame**, integrated: with `η = y' + (x − c y)/s`, `z_β = (c y − x)/s`,
`∫ (y'² − y² + w × w') = ∫ η² + [y z_β]`. -/
theorem integral_core_eq {θ : ℝ} (hs : sin θ ≠ 0) {x y : ℝ → ℝ} {Lx Ly : NNReal}
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) {a b : ℝ} :
    IntervalIntegrable (fun t => (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) volume a b ∧
    ∫ t in a..b, (deriv y t ^ 2 - y t ^ 2 + W θ x y t) =
      (∫ t in a..b, (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) +
        (y b * ((cos θ * y b - x b) / sin θ) - y a * ((cos θ * y a - x a) / sin θ)) := by
  have hxac := ac_of_lipschitz hx a b
  have hyac := ac_of_lipschitz hy a b
  have hzac : AbsolutelyContinuousOnInterval
      (fun t => (sin θ)⁻¹ * (cos θ * y t - x t)) a b :=
    ((hyac.const_mul (cos θ)).fun_sub hxac).const_mul (sin θ)⁻¹
  have hPac := hyac.fun_mul hzac
  have hFTC := hPac.integral_deriv_eq_sub
  have iP := hPac.intervalIntegrable_deriv
  have iE := intervalIntegrable_E hy a b
  have iW := intervalIntegrable_W (θ := θ) hx hy a b
  have hae : ∀ᵐ t, t ∈ Ι a b → (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2 =
      (deriv y t ^ 2 - y t ^ 2 + W θ x y t) -
        deriv (fun i => y i * ((sin θ)⁻¹ * (cos θ * y i - x i))) t := by
    filter_upwards [hx.ae_differentiableAt, hy.ae_differentiableAt] with t hdx hdy _
    have hd : HasDerivAt (fun i => y i * ((sin θ)⁻¹ * (cos θ * y i - x i)))
        (deriv y t * ((sin θ)⁻¹ * (cos θ * y t - x t)) +
          y t * ((sin θ)⁻¹ * (cos θ * deriv y t - deriv x t))) t :=
      hdy.hasDerivAt.mul (((hdy.hasDerivAt.const_mul (cos θ)).sub hdx.hasDerivAt).const_mul
        (sin θ)⁻¹)
    rw [hd.deriv, W]
    field_simp
    linear_combination (y t ^ 2) * sin_sq_add_cos_sq θ
  have iS : IntervalIntegrable (fun t => (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2)
      volume a b :=
    ((iE.add iW).sub iP).congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae] with t ht h
      exact (h ht).symm)
  refine ⟨iS, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub (iE.add iW) iP, hFTC]
  field_simp
  ring

/-! ## Theorem 9.6.2 at the split `m = φ` -/

section SumOfSquares

variable (θ φ : ℝ) (x y ϖ ϱ : ℝ → ℝ)

/-- The negative second variation in the proof of Theorem 9.6.2 (with `E(p) = p'² − p²`,
`k = cot θ`, `χ = θ − φ`, `z_α = (y − c x)/s`, `z_β = (c y − x)/s`):
`∫₀^θ (E(x) + E(y)) − k (x(0)² + y(θ)²) + ∫_φ^θ E(ϖ) + ∫₀^χ E(ϱ) + ∫_φ^χ w × w'
  + (x z_α)(φ) − (y z_β)(χ)`. -/
def sosS : ℝ :=
  (∫ t in (0:ℝ)..θ, (deriv x t ^ 2 - x t ^ 2)) + (∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2)) -
    cos θ / sin θ * (x 0 ^ 2 + y θ ^ 2) + (∫ t in φ..θ, (deriv ϖ t ^ 2 - ϖ t ^ 2)) +
    (∫ t in (0:ℝ)..(θ - φ), (deriv ϱ t ^ 2 - ϱ t ^ 2)) + (∫ t in φ..(θ - φ), W θ x y t) +
    x φ * ((y φ - cos θ * x φ) / sin θ) -
    y (θ - φ) * ((cos θ * y (θ - φ) - x (θ - φ)) / sin θ)

/-- The squares of (9.4) at the split `m = φ`: the arm square `η²` on `[φ, χ]`, and the squares
`(x' + x cot(θ − t))²` on `[0, θ]`, `(y' − y cot t)²` on `[0, φ] ∪ [χ, θ]`,
`(ϖ' + ϖ cot(θ − t))²` on `[φ, θ]`, `(ϱ' − ϱ cot t)²` on `[0, χ]`. -/
def sosSquares : ℝ :=
  (∫ t in (0:ℝ)..θ, (deriv x t + x t * gR θ t) ^ 2) +
    (∫ t in φ..(θ - φ), (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) +
    (∫ t in (0:ℝ)..φ, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in (θ - φ)..θ, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in φ..θ, (deriv ϖ t + ϖ t * gR θ t) ^ 2) +
    (∫ t in (0:ℝ)..(θ - φ), (deriv ϱ t - ϱ t * gL 0 t) ^ 2)

/-- The height term `Σ_φ` of (9.4). -/
def sosHeight : ℝ :=
  gR θ φ * x φ ^ 2 + gL 0 φ * y φ ^ 2 + x φ * ((y φ - cos θ * x φ) / sin θ) -
    y φ * ((cos θ * y φ - x φ) / sin θ)

/-- `Σ_φ = s w₂(φ)²/(sin φ sin(θ − φ))`, `w₂ = (x sin t + y sin(θ − t))/s`. -/
theorem sosHeight_mul (hs : sin θ ≠ 0) (h1 : sin φ ≠ 0) (h2 : sin (θ - φ) ≠ 0) :
    sosHeight θ φ x y * (sin φ * sin (θ - φ) * sin θ) =
      (x φ * sin φ + y φ * sin (θ - φ)) ^ 2 := by
  unfold sosHeight gR gL
  rw [sub_zero]
  have e1 : sin θ * cos (θ - φ) - cos θ * sin (θ - φ) = sin φ := by
    rw [← sin_sub]; ring_nf
  have e2 : sin θ * cos φ - cos θ * sin φ = sin (θ - φ) := by rw [sin_sub]
  field_simp
  linear_combination (x φ ^ 2 * sin φ) * e1 + (y φ ^ 2 * sin (θ - φ)) * e2

variable {Lx Ly Lp Lr : NNReal}

/-- **Theorem 9.6.2** (the sum of squares (9.4)) at the split `m = φ`, for Lipschitz data with
the end conditions (9.3): `x(θ) = y(0) = 0`, `ϖ(θ) = 0`, `ϖ(φ) = −x(φ)`, `ϱ(0) = 0`,
`ϱ(χ) = −y(χ)`. The six squares are integrable. -/
theorem sosS_eq (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ)) :
    IntervalIntegrable (fun t => (deriv x t + x t * gR θ t) ^ 2) volume 0 θ ∧
    IntervalIntegrable (fun t => (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) volume φ
      (θ - φ) ∧
    IntervalIntegrable (fun t => (deriv y t - y t * gL 0 t) ^ 2) volume 0 φ ∧
    IntervalIntegrable (fun t => (deriv y t - y t * gL 0 t) ^ 2) volume (θ - φ) θ ∧
    IntervalIntegrable (fun t => (deriv ϖ t + ϖ t * gR θ t) ^ 2) volume φ θ ∧
    IntervalIntegrable (fun t => (deriv ϱ t - ϱ t * gL 0 t) ^ 2) volume 0 (θ - φ) ∧
    sosS θ φ x y ϖ ϱ = sosSquares θ φ x y ϖ ϱ + sosHeight θ φ x y := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).ne'
  obtain ⟨ix, ex⟩ := integral_E_singR hx (a := 0) (c := θ) hθ0 (by linarith) hxθ
  obtain ⟨iy1, ey1⟩ := integral_E_singL hy (c := 0) (b := φ) hφ0 (by linarith) hy0
  obtain ⟨iy2, ey2⟩ := integral_E_regL hy (a := θ - φ) (b := θ) (c := 0) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨ic, ec⟩ := integral_core_eq hs hx hy (a := φ) (b := θ - φ)
  obtain ⟨ip, ep⟩ := integral_E_singR hp (a := φ) (c := θ) (by linarith) (by linarith) hpθ
  obtain ⟨ir, er⟩ := integral_E_singL hr (c := 0) (b := θ - φ) (by linarith) (by linarith) hr0
  refine ⟨ix, ic, iy1, iy2, ip, ir, ?_⟩
  have iE := intervalIntegrable_E hy
  have iW := intervalIntegrable_W (θ := θ) hx hy φ (θ - φ)
  have hsplit : ∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2) =
      (∫ t in (0:ℝ)..φ, (deriv y t ^ 2 - y t ^ 2)) +
        (∫ t in φ..(θ - φ), (deriv y t ^ 2 - y t ^ 2)) +
        ∫ t in (θ - φ)..θ, (deriv y t ^ 2 - y t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iE 0 φ) (iE φ (θ - φ)),
      intervalIntegral.integral_add_adjacent_intervals (iE 0 (θ - φ)) (iE (θ - φ) θ)]
  have hcore : ∫ t in φ..(θ - φ), (deriv y t ^ 2 - y t ^ 2 + W θ x y t) =
      (∫ t in φ..(θ - φ), (deriv y t ^ 2 - y t ^ 2)) + ∫ t in φ..(θ - φ), W θ x y t :=
    intervalIntegral.integral_add (iE φ (θ - φ)) iW
  have g1 : gR θ 0 = cos θ / sin θ := by simp [gR]
  have g2 : gL 0 θ = cos θ / sin θ := by simp [gL]
  have g3 : gL 0 (θ - φ) = gR θ φ := by simp only [gL, gR, sub_zero]
  unfold sosS sosSquares sosHeight
  rw [hsplit]
  rw [g1] at ex
  rw [g2] at ey2
  rw [hpφ, neg_sq] at ep
  rw [hrχ, neg_sq, g3] at er
  rw [g3] at ey2
  linarith

/-- A square with vanishing integral over `[a, b]` vanishes a.e. on `(a, b)`. -/
theorem ae_eq_zero_of_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (h : ∫ t in a..b, f t ^ 2 = 0) : ∀ᵐ t, t ∈ Ioo a b → f t = 0 := by
  have h0 : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)] (fun t => f t ^ 2) :=
    Filter.Eventually.of_forall fun t => sq_nonneg (f t)
  have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab h0 hi).1 h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at this
  filter_upwards [this] with t ht htI
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (ht (Ioo_subset_Ioc_self htI))

theorem integral_sq_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, f t ^ 2 :=
  intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg (f t)

theorem sosHeight_nonneg (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2) :
    0 ≤ sosHeight θ φ x y := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have h1 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have h2 : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := sosHeight_mul θ φ x y hs.ne' h1.ne' h2.ne'
  have hd : 0 < sin φ * sin (θ - φ) * sin θ := by positivity
  by_contra hneg
  rw [not_le] at hneg
  have : sosHeight θ φ x y * (sin φ * sin (θ - φ) * sin θ) < 0 := mul_neg_of_neg_of_pos hneg hd
  rw [hm] at this
  linarith [sq_nonneg (x φ * sin φ + y φ * sin (θ - φ))]

/-- **Theorem 9.6.2** (nonnegativity of the negative second variation). -/
theorem sosS_nonneg (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ)) :
    0 ≤ sosS θ φ x y ϖ ϱ := by
  obtain ⟨-, -, -, -, -, -, he⟩ :=
    sosS_eq θ φ x y ϖ ϱ hθ0 hθ1 hφ0 hφθ hx hy hp hr hxθ hy0 hpθ hpφ hr0 hrχ
  rw [he]
  have := sosHeight_nonneg θ φ x y hθ0 hθ1 hφ0 hφθ
  unfold sosSquares
  have := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) hθ0.le
  have := integral_sq_nonneg (f := fun t => deriv y t + (x t - cos θ * y t) / sin θ)
    (a := φ) (b := θ - φ) (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) hφ0.le
  have := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := θ - φ) (b := θ)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv ϖ t + ϖ t * gR θ t) (a := φ) (b := θ)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv ϱ t - ϱ t * gL 0 t) (a := 0) (b := θ - φ)
    (by linarith)
  linarith

/-- **Theorem 9.6.2** (equality case): if the negative second variation vanishes, every square
of (9.4) vanishes a.e. and so does the height `x(φ) sin φ + y(φ) sin(θ − φ)`. -/
theorem sosS_eq_zero (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ))
    (h0 : sosS θ φ x y ϖ ϱ = 0) :
    (∀ᵐ t, t ∈ Ioo 0 θ → deriv x t + x t * gR θ t = 0) ∧
    (∀ᵐ t, t ∈ Ioo φ (θ - φ) → deriv y t + (x t - cos θ * y t) / sin θ = 0) ∧
    (∀ᵐ t, t ∈ Ioo 0 φ → deriv y t - y t * gL 0 t = 0) ∧
    (∀ᵐ t, t ∈ Ioo (θ - φ) θ → deriv y t - y t * gL 0 t = 0) ∧
    x φ * sin φ + y φ * sin (θ - φ) = 0 := by
  have hpi := pi_pos
  obtain ⟨i1, i2, i3, i4, -, -, he⟩ :=
    sosS_eq θ φ x y ϖ ϱ hθ0 hθ1 hφ0 hφθ hx hy hp hr hxθ hy0 hpθ hpφ hr0 hrχ
  rw [h0] at he
  have hH := sosHeight_nonneg θ φ x y hθ0 hθ1 hφ0 hφθ
  unfold sosSquares at he
  have n1 := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) hθ0.le
  have n2 := integral_sq_nonneg (f := fun t => deriv y t + (x t - cos θ * y t) / sin θ)
    (a := φ) (b := θ - φ) (by linarith)
  have n3 := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) hφ0.le
  have n4 := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := θ - φ) (b := θ)
    (by linarith)
  have n5 := integral_sq_nonneg (f := fun t => deriv ϖ t + ϖ t * gR θ t) (a := φ) (b := θ)
    (by linarith)
  have n6 := integral_sq_nonneg (f := fun t => deriv ϱ t - ϱ t * gL 0 t) (a := 0) (b := θ - φ)
    (by linarith)
  refine ⟨ae_eq_zero_of_integral_sq hθ0.le i1 (by linarith),
    ae_eq_zero_of_integral_sq (by linarith) i2 (by linarith),
    ae_eq_zero_of_integral_sq hφ0.le i3 (by linarith),
    ae_eq_zero_of_integral_sq (by linarith) i4 (by linarith), ?_⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have h1 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have h2 : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := sosHeight_mul θ φ x y hs.ne' h1.ne' h2.ne'
  have hz : sosHeight θ φ x y = 0 := by linarith
  rw [hz, zero_mul] at hm
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hm.symm

end SumOfSquares

end AngledSofa.Acute.Conc96.Sq
