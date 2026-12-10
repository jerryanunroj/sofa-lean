import SofaProof.Obtuse.PatternI.S1948Poly

/-!
# Theorem 19.4.8: the areas of the fans and the cycle integrals

The six fan regions of the count (`lowB`, `lowD`, `upA`, `upB`, `penB`, `penD`) are images of
slabs under `Φ(t, μ) = q(t) + μ v_α(t)` and `Ψ(t, λ) = q(t) + λ v_β(t)`. The area formula
(19.10) with the Jacobians `−(sF + μ)`, `sG − λ` bounds their areas by one-dimensional
integrals; for the upper fans the bound is an equality, because `Φ` and `Ψ` are injective there
(`injOn_fanA_up`, `injOn_fanB_up`, from (M)).

The same integrals are the signed areas `J` of the closing curves of the fan formula
(`cycJ_fan`): this file evaluates the four cycle integrals used in the proof of
Theorem 19.4.8, and proves the additivity of `J(q|_I)` along the corner path.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The fan depths -/

/-- The `α`-depth from the corner to the floor: `μ₀(t) = −q₂/sin(θ − t)`. -/
def mA0 (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := -(cornerH θ K t / sin (θ - t))

/-- The `β`-depth from the corner to the floor: `λ₀(t) = q₂/sin t`. -/
def mB0 (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := cornerH θ K t / sin t

/-- The `α`-depth from the corner to the height `Y`. -/
def mAY (θ : ℝ) (K : Set ℝ²) (Y t : ℝ) : ℝ := (Y - cornerH θ K t) / sin (θ - t)

/-- The `β`-depth from the corner to the height `Y`. -/
def mBY (θ : ℝ) (K : Set ℝ²) (Y t : ℝ) : ℝ := (cornerH θ K t - Y) / sin t

theorem lint_Ioo_eq {r e : ℝ} (hre : r ≤ e) {Φ : ℝ → ℝ≥0∞} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc r e)) (hG0 : ∀ x ∈ Ioo r e, 0 ≤ G x)
    (hΦ : ∀ x ∈ Ioo r e, Φ x = ENNReal.ofReal (G x)) :
    ∫⁻ x in Ioo r e, Φ x = ENNReal.ofReal (∫ x in r..e, G x) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo hΦ, intervalIntegral.integral_of_le hre,
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
  · exact (hG.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hG0)

theorem lint_Icc_eq {r e : ℝ} (hre : r ≤ e) {Φ : ℝ → ℝ≥0∞} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc r e)) (hG0 : ∀ x ∈ Ioo r e, 0 ≤ G x)
    (hΦ : ∀ x ∈ Ioo r e, Φ x = ENNReal.ofReal (G x)) :
    ∫⁻ x in Icc r e, Φ x = ENNReal.ofReal (∫ x in r..e, G x) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact lint_Ioo_eq hre hG hG0 hΦ

@[simp] theorem mk_zero (x y : ℝ) : (!₂[x, y] : ℝ²) 0 = x := rfl
@[simp] theorem mk_one (x y : ℝ) : (!₂[x, y] : ℝ²) 1 = y := rfl

theorem measurable_p0 : Measurable fun p : ℝ² => p 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable

theorem measurable_p1 : Measurable fun p : ℝ² => p 1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

section
variable {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b)
include H

theorem Hyp1948.sinA_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin (θ - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, H.hθπ])

theorem Hyp1948.sinB_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, H.hθπ])

theorem Hyp1948.Icc_sub {r e : ℝ} (hr : 0 < r) (he : e < θ) : Icc r e ⊆ Ioo 0 θ :=
  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem Hyp1948.contF {r e : ℝ} (hr : 0 < r) (he : e < θ) : ContinuousOn (armF θ K) (Icc r e) :=
  (continuousOn_armF_reg H.hθ1 H.hθπ H.reg).mono
    fun t ht => ⟨(H.Icc_sub hr he ht).1.le, (H.Icc_sub hr he ht).2.le⟩

theorem Hyp1948.contG {r e : ℝ} (hr : 0 < r) (he : e < θ) : ContinuousOn (armG θ K) (Icc r e) :=
  (continuousOn_armG_reg H.hθ1 H.hθπ H.reg).mono
    fun t ht => ⟨(H.Icc_sub hr he ht).1.le, (H.Icc_sub hr he ht).2.le⟩

theorem Hyp1948.contMA {r e : ℝ} (hr : 0 < r) (he : e < θ) (f : ℝ → ℝ) (hf : Continuous f) :
    ContinuousOn (fun t => f t / sin (θ - t)) (Icc r e) :=
  hf.continuousOn.div (by fun_prop) fun t ht => (H.sinA_pos (H.Icc_sub hr he ht)).ne'

theorem Hyp1948.contMB {r e : ℝ} (hr : 0 < r) (he : e < θ) (f : ℝ → ℝ) (hf : Continuous f) :
    ContinuousOn (fun t => f t / sin t) (Icc r e) :=
  hf.continuousOn.div (by fun_prop) fun t ht => (H.sinB_pos (H.Icc_sub hr he ht)).ne'

theorem Hyp1948.measJA : Measurable fun p : ℝ² => -(sin θ * armFc θ K (p 0) + p 1) :=
  ((measurable_const.mul ((continuous_armFc H.hθ1 H.hθπ H.reg).measurable.comp measurable_p0)).add
    measurable_p1).neg

theorem Hyp1948.measJB : Measurable fun p : ℝ² => sin θ * armGc θ K (p 0) - p 1 :=
  (measurable_const.mul ((continuous_armGc H.hθ1 H.hθπ H.reg).measurable.comp measurable_p0)).sub
    measurable_p1

theorem Hyp1948.measDiv (f : ℝ → ℝ) (hf : Continuous f) (g : ℝ → ℝ) (hg : Continuous g) :
    Measurable fun t => f t / g t :=
  hf.measurable.div hg.measurable

/-! ## The areas of the fans -/

/-- `|lowB| ≤ ∫_φ^a (sF μ₀ + μ₀²/2)`. -/
theorem volume_lowB :
    volume (lowB θ K φ a) ≤
      ENNReal.ofReal (∫ t in φ..a, (sin θ * armF θ K t * mA0 θ K t + mA0 θ K t ^ 2 / 2)) := by
  have hs := H.sin_pos
  have hcH := continuous_cornerH_of H.reg.isCap
  have hφ := H.hφ
  have hb := H.b_lt
  have hab := H.hab
  have hbχ := H.hbχ
  have hlo : Measurable (mA0 θ K) :=
    (H.measDiv _ hcH (fun t => sin (θ - t)) (by fun_prop)).neg
  refine (volume_image_le_slab (f' := dFanA θ K) measurableSet_Ioo hlo measurable_const
    (fun p hp => hasFDerivAt_fanA H.hθ1 H.hθπ H.reg ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    H.measJA (fun p hp => by
      rw [det_fanA, armFc_eq ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩])).trans (le_of_eq ?_)
  refine lint_Ioo_eq H.hφa ?_ ?_ ?_
  · have hF := H.contF hφ (show a < θ by linarith)
    have hm : ContinuousOn (mA0 θ K) (Icc φ a) :=
      (H.contMA hφ (show a < θ by linarith) _ hcH).neg
    exact ((continuousOn_const.mul hF).mul hm).add ((hm.pow 2).div_const 2)
  · intro x hx
    have hF := H.Fneg x ⟨hx.1.le, hx.2⟩
    have hq := H.floor x ⟨hx.1.le, by linarith [hx.2]⟩
    have hsx := H.sinA_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : mA0 θ K x ≤ 0 := neg_nonpos.2 (div_nonneg hq hsx.le)
    have : 0 ≤ sin θ * armF θ K x * mA0 θ K x :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs.le hF.le) hm
    positivity
  · intro x hx
    have hF := H.Fneg x ⟨hx.1.le, hx.2⟩
    have hq := H.floor x ⟨hx.1.le, by linarith [hx.2]⟩
    have hsx := H.sinA_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hFc : armFc θ K x = armF θ K x := armFc_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : mA0 θ K x ≤ 0 := neg_nonpos.2 (div_nonneg hq hsx.le)
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hFc, abs_neg]
    rw [lintegral_abs_add_neg hm (by nlinarith)]
    congr 1; unfold mA0; ring

/-- `|lowD| ≤ ∫_b^χ (−sG λ₀ + λ₀²/2)`. -/
theorem volume_lowD :
    volume (lowD θ K b χ) ≤
      ENNReal.ofReal (∫ t in b..χ, (-(sin θ * armG θ K t * mB0 θ K t) + mB0 θ K t ^ 2 / 2)) := by
  have hs := H.sin_pos
  have hcH := continuous_cornerH_of H.reg.isCap
  have ha := H.a_pos
  have hχ := H.hχ
  have hab := H.hab
  have hφa := H.hφa
  have hhi : Measurable (mB0 θ K) := H.measDiv _ hcH (fun t => sin t) (by fun_prop)
  refine (volume_image_le_slab (f' := dFanB θ K) measurableSet_Ioo measurable_const hhi
    (fun p hp => hasFDerivAt_fanB H.hθ1 H.hθπ H.reg ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    H.measJB (fun p hp => by
      rw [det_fanB, armGc_eq ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩])).trans (le_of_eq ?_)
  refine lint_Ioo_eq H.hbχ ?_ ?_ ?_
  · have hG := H.contG (show 0 < b by linarith) hχ
    have hm : ContinuousOn (mB0 θ K) (Icc b χ) := H.contMB (show 0 < b by linarith) hχ _ hcH
    exact ((continuousOn_const.mul hG).mul hm).neg.add ((hm.pow 2).div_const 2)
  · intro x hx
    have hG := H.Gneg x ⟨hx.1, hx.2.le⟩
    have hq := H.floor x ⟨by linarith [hx.1], hx.2.le⟩
    have hsx := H.sinB_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : 0 ≤ mB0 θ K x := div_nonneg hq hsx.le
    have : sin θ * armG θ K x * mB0 θ K x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le hG.le) hm
    have : 0 ≤ mB0 θ K x ^ 2 / 2 := by positivity
    linarith
  · intro x hx
    have hG := H.Gneg x ⟨hx.1, hx.2.le⟩
    have hq := H.floor x ⟨by linarith [hx.1], hx.2.le⟩
    have hsx := H.sinB_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hGc : armGc θ K x = armG θ K x := armGc_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : 0 ≤ mB0 θ K x := div_nonneg hq hsx.le
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hGc]
    have e : ∀ y : ℝ, |sin θ * armG θ K x - y| = |-(sin θ * armG θ K x) + y| := fun y => by
      rw [abs_sub_comm]; ring_nf
    simp only [e]
    rw [lintegral_abs_add_pos hm (by nlinarith)]
    congr 1; ring

/-- `|upA| = ∫_a^b (sF μ_Y + μ_Y²/2)`, since `Φ` is injective on the upper fan. -/
theorem volume_upA {Y : ℝ} (hY : 1 < Y) :
    volume (upA θ K a b Y) =
      ENNReal.ofReal (∫ t in a..b, (sin θ * armF θ K t * mAY θ K Y t + mAY θ K Y t ^ 2 / 2)) := by
  have hs := H.sin_pos
  have hcH := continuous_cornerH_of H.reg.isCap
  have ha := H.a_pos
  have hb := H.b_lt
  have hab := H.hab
  have hhi : Measurable (mAY θ K Y) :=
    H.measDiv (fun t => Y - cornerH θ K t) (by fun_prop) (fun t => sin (θ - t)) (by fun_prop)
  have hinj : InjOn (fanA θ K) (slab (Icc a b) (fun _ => 0) (mAY θ K Y)) :=
    (injOn_fanA_up H.M (by linarith [H.hθπ])).mono fun p (hp : p ∈ slab (Icc a b) (fun _ => 0) (mAY θ K Y)) =>
      show p ∈ {p : ℝ² | p 0 ∈ Icc a b ∧ 0 < p 1} from ⟨hp.1, hp.2.1⟩
  refine (volume_image_eq_slab (f' := dFanA θ K) measurableSet_Icc measurable_const hhi
    (fun p hp => hasFDerivAt_fanA H.hθ1 H.hθπ H.reg ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    hinj H.measJA (fun p hp => by
      rw [det_fanA, armFc_eq ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩])).trans ?_
  have hF0 : ∀ x ∈ Icc a b, 0 ≤ armF θ K x := fun x hx =>
    armF_nonneg_of_M H.hθ1 H.hθπ H.reg ha hab hb H.M hx
  have hm0 : ∀ x ∈ Icc a b, 0 ≤ mAY θ K Y x := fun x hx =>
    div_nonneg (by linarith [H.top x hx]) (H.sinA_pos (H.Icc_sub ha hb hx)).le
  refine lint_Icc_eq hab.le ?_ ?_ ?_
  · have hF := H.contF ha hb
    have hm : ContinuousOn (mAY θ K Y) (Icc a b) :=
      H.contMA ha hb (fun t => Y - cornerH θ K t) (by fun_prop)
    exact ((continuousOn_const.mul hF).mul hm).add ((hm.pow 2).div_const 2)
  · intro x hx
    have h1 := hF0 x (Ioo_subset_Icc_self hx)
    have h2 := hm0 x (Ioo_subset_Icc_self hx)
    positivity
  · intro x hx
    have hFc : armFc θ K x = armF θ K x := armFc_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hFc, abs_neg]
    rw [lintegral_abs_add_pos (hm0 x (Ioo_subset_Icc_self hx))
      (by have := hF0 x (Ioo_subset_Icc_self hx); nlinarith)]
    congr 1; ring

/-- `|upB| = ∫_a^b (−sG λ_Y + λ_Y²/2)`, since `Ψ` is injective on the upper fan. -/
theorem volume_upB {Y : ℝ} (hY : 1 < Y) :
    volume (upB θ K a b Y) =
      ENNReal.ofReal (∫ t in a..b, (-(sin θ * armG θ K t * mBY θ K Y t) + mBY θ K Y t ^ 2 / 2)) := by
  have hs := H.sin_pos
  have hcH := continuous_cornerH_of H.reg.isCap
  have ha := H.a_pos
  have hb := H.b_lt
  have hab := H.hab
  have hlo : Measurable (mBY θ K Y) :=
    H.measDiv (fun t => cornerH θ K t - Y) (by fun_prop) (fun t => sin t) (by fun_prop)
  have hinj : InjOn (fanB θ K) (slab (Icc a b) (mBY θ K Y) (fun _ => 0)) :=
    (injOn_fanB_up H.M (by linarith [H.hθπ])).mono fun p (hp : p ∈ slab (Icc a b) (mBY θ K Y) (fun _ => 0)) =>
      show p ∈ {p : ℝ² | p 0 ∈ Icc a b ∧ p 1 < 0} from ⟨hp.1, hp.2.2⟩
  refine (volume_image_eq_slab (f' := dFanB θ K) measurableSet_Icc hlo measurable_const
    (fun p hp => hasFDerivAt_fanB H.hθ1 H.hθπ H.reg ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    hinj H.measJB (fun p hp => by
      rw [det_fanB, armGc_eq ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩])).trans ?_
  have hG0 : ∀ x ∈ Icc a b, 0 ≤ armG θ K x := fun x hx =>
    armG_nonneg_of_M H.hθ1 H.hθπ H.reg ha hab hb H.M hx
  have hm0 : ∀ x ∈ Icc a b, mBY θ K Y x ≤ 0 := fun x hx =>
    div_nonpos_of_nonpos_of_nonneg (by linarith [H.top x hx]) (H.sinB_pos (H.Icc_sub ha hb hx)).le
  refine lint_Icc_eq hab.le ?_ ?_ ?_
  · have hG := H.contG ha hb
    have hm : ContinuousOn (mBY θ K Y) (Icc a b) :=
      H.contMB ha hb (fun t => cornerH θ K t - Y) (by fun_prop)
    exact ((continuousOn_const.mul hG).mul hm).neg.add ((hm.pow 2).div_const 2)
  · intro x hx
    have h1 := hG0 x (Ioo_subset_Icc_self hx)
    have h2 := hm0 x (Ioo_subset_Icc_self hx)
    have : sin θ * armG θ K x * mBY θ K Y x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le h1) h2
    have : 0 ≤ mBY θ K Y x ^ 2 / 2 := by positivity
    linarith
  · intro x hx
    have hGc : armGc θ K x = armG θ K x := armGc_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hGc]
    have e : ∀ y : ℝ, |sin θ * armG θ K x - y| = |-(sin θ * armG θ K x) + y| := fun y => by
      rw [abs_sub_comm]; ring_nf
    simp only [e]
    rw [lintegral_abs_add_neg (hm0 x (Ioo_subset_Icc_self hx))
      (by have := hG0 x (Ioo_subset_Icc_self hx); nlinarith)]
    congr 1; ring

/-- `|penB| ≤ ∫_φ^θ s² (F⁻)²/2`. -/
theorem volume_penB :
    volume (penB θ K φ) ≤
      ENNReal.ofReal (∫ t in φ..θ, (sin θ ^ 2 / 2 * max (-armF θ K t) 0 ^ 2)) := by
  have hs := H.sin_pos
  have hφ := H.hφ
  have hφθ : φ < θ := by linarith [H.hφa, H.hab, H.b_lt]
  have hhi : Measurable fun t => -(sin θ * armFc θ K t) :=
    (measurable_const.mul (continuous_armFc H.hθ1 H.hθπ H.reg).measurable).neg
  refine (volume_image_le_slab (f' := dFanA θ K) measurableSet_Ioo measurable_const hhi
    (fun p hp => hasFDerivAt_fanA H.hθ1 H.hθπ H.reg ⟨by linarith [hp.1.1], hp.1.2⟩)
    H.measJA (fun p hp => by
      rw [det_fanA, armFc_eq ⟨by linarith [hp.1.1], hp.1.2.le⟩])).trans (le_of_eq ?_)
  refine lint_Ioo_eq hφθ.le ?_ (fun x _ => by positivity) ?_
  · have hF := (continuousOn_armF_reg H.hθ1 H.hθπ H.reg).mono
      (show Icc φ θ ⊆ Icc 0 θ from fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    exact continuousOn_const.mul ((ContinuousOn.sup hF.neg continuousOn_const).pow 2)
  · intro x hx
    have hFc : armFc θ K x = armF θ K x := armFc_eq ⟨by linarith [hx.1], hx.2.le⟩
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hFc, abs_neg]
    rcases le_or_gt 0 (armF θ K x) with hF | hF
    · have he : Ioo (0 : ℝ) (-(sin θ * armF θ K x)) = ∅ :=
        Ioo_eq_empty (by nlinarith)
      rw [he, Measure.restrict_empty, lintegral_zero_measure, max_eq_right (by linarith)]
      simp
    · rw [lintegral_abs_add_neg (by nlinarith) (by linarith), max_eq_left (by linarith)]
      congr 1; ring

/-- `|penD| ≤ ∫_0^χ s² (G⁻)²/2`. -/
theorem volume_penD :
    volume (penD θ K χ) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..χ, (sin θ ^ 2 / 2 * max (-armG θ K t) 0 ^ 2)) := by
  have hs := H.sin_pos
  have hχ := H.hχ
  have hχ0 : 0 < χ := by linarith [H.a_pos, H.hab, H.hbχ]
  have hlo : Measurable fun t => sin θ * armGc θ K t :=
    measurable_const.mul (continuous_armGc H.hθ1 H.hθπ H.reg).measurable
  refine (volume_image_le_slab (f' := dFanB θ K) measurableSet_Ioo hlo measurable_const
    (fun p hp => hasFDerivAt_fanB H.hθ1 H.hθπ H.reg ⟨hp.1.1, by linarith [hp.1.2]⟩)
    H.measJB (fun p hp => by
      rw [det_fanB, armGc_eq ⟨hp.1.1.le, by linarith [hp.1.2]⟩])).trans (le_of_eq ?_)
  refine lint_Ioo_eq hχ0.le ?_ (fun x _ => by positivity) ?_
  · have hG := (continuousOn_armG_reg H.hθ1 H.hθπ H.reg).mono
      (show Icc 0 χ ⊆ Icc 0 θ from fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    exact continuousOn_const.mul ((ContinuousOn.sup hG.neg continuousOn_const).pow 2)
  · intro x hx
    have hGc : armGc θ K x = armG θ K x := armGc_eq ⟨hx.1.le, by linarith [hx.2]⟩
    simp only [mk_zero, mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hGc]
    rcases le_or_gt 0 (armG θ K x) with hG | hG
    · have he : Ioo (sin θ * armG θ K x) 0 = ∅ := Ioo_eq_empty (by nlinarith)
      rw [he, Measure.restrict_empty, lintegral_zero_measure, max_eq_right (by linarith)]
      simp
    · have e : ∀ y : ℝ, |sin θ * armG θ K x - y| = |-(sin θ * armG θ K x) + y| := fun y => by
        rw [abs_sub_comm]; ring_nf
      simp only [e]
      rw [lintegral_abs_add_pos (by nlinarith) (by linarith), max_eq_left (by linarith)]
      congr 1; ring

/-! ## The cycle integrals -/

/-- The derivative of the corner path. -/
def dqI (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² := armG θ K t • v (al θ t) + armF θ K t • v (be t)

theorem Hyp1948.hasDerivAt_q {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (innerC θ K) (dqI θ K t) t :=
  hasDerivAt_innerC_reg H.hθ1 H.hθπ H.reg ht

theorem Hyp1948.contDq {r e : ℝ} (hr : 0 < r) (he : e < θ) : ContinuousOn (dqI θ K) (Icc r e) :=
  ((H.contG hr he).smul (continuous_v.comp (by unfold al; fun_prop)).continuousOn).add
    ((H.contF hr he).smul (continuous_v.comp (by unfold be; fun_prop)).continuousOn)

theorem Hyp1948.diff_cornerH {t : ℝ} (ht : t ∈ Ioo 0 θ) : DifferentiableAt ℝ (cornerH θ K) t :=
  (hasDerivAt_coord (H.hasDerivAt_q ht) 1).differentiableAt

/-- The fan formula along `α`: `J(C_α) = ∫ (−sF m − m²/2)`. -/
theorem Hyp1948.cycA {r e h : ℝ} (hr : 0 < r) (hre : r ≤ e) (he : e < θ) {m : ℝ → ℝ}
    (hm : ∀ t ∈ Icc r e, DifferentiableAt ℝ m t)
    (hX : ∀ t ∈ Icc r e, cornerH θ K t + m t * sin (θ - t) = h) :
    cycJ (innerC θ K) (fun t => innerC θ K t + m t • v (al θ t)) r e =
      ∫ t in r..e, (-(sin θ * armF θ K t * m t) - m t ^ 2 / 2) := by
  have := cycJ_fan (c := π / 2 - θ) (h := h) (dq := dqI θ K) hre
    (fun t ht => H.hasDerivAt_q (H.Icc_sub hr he ht)) (H.contDq hr he)
    (fun t ht => (hm t ht).hasDerivAt)
    (fun t ht => by
      have := add_v_al_one θ (innerC θ K t) t (m t)
      unfold al at this; rw [this]; exact hX t ht)
  refine this.trans (intervalIntegral.integral_congr fun t _ => ?_)
  rw [Acute.cross_v, show t + (π / 2 - θ) = al θ t from rfl, dqI, inner_deriv_u_al]
  ring

/-- The fan formula along `β`: `J(C_β) = ∫ (sG m − m²/2)`. -/
theorem Hyp1948.cycB {r e h : ℝ} (hr : 0 < r) (hre : r ≤ e) (he : e < θ) {m : ℝ → ℝ}
    (hm : ∀ t ∈ Icc r e, DifferentiableAt ℝ m t)
    (hX : ∀ t ∈ Icc r e, cornerH θ K t - m t * sin t = h) :
    cycJ (innerC θ K) (fun t => innerC θ K t + m t • v (be t)) r e =
      ∫ t in r..e, (sin θ * armG θ K t * m t - m t ^ 2 / 2) := by
  have := cycJ_fan (c := π / 2) (h := h) (dq := dqI θ K) hre
    (fun t ht => H.hasDerivAt_q (H.Icc_sub hr he ht)) (H.contDq hr he)
    (fun t ht => (hm t ht).hasDerivAt)
    (fun t ht => by
      have := add_v_be_one (innerC θ K t) t (m t)
      unfold be at this; rw [this]; exact hX t ht)
  refine this.trans (intervalIntegral.integral_congr fun t _ => ?_)
  rw [Acute.cross_v, show t + π / 2 = be t from rfl, dqI, inner_deriv_u_be]
  ring

theorem Hyp1948.diffA {r e : ℝ} (hr : 0 < r) (he : e < θ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc r e, DifferentiableAt ℝ f t) :
    ∀ t ∈ Icc r e, DifferentiableAt ℝ (fun t => f t / sin (θ - t)) t := fun t ht =>
  (hf t ht).div ((differentiableAt_id.const_sub θ).sin)
    (H.sinA_pos (H.Icc_sub hr he ht)).ne'

theorem Hyp1948.diffB {r e : ℝ} (hr : 0 < r) (he : e < θ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc r e, DifferentiableAt ℝ f t) :
    ∀ t ∈ Icc r e, DifferentiableAt ℝ (fun t => f t / sin t) t := fun t ht =>
  (hf t ht).div differentiableAt_id.sin (H.sinB_pos (H.Icc_sub hr he ht)).ne'

/-- `I_{αB} = J(C_α[φ, a])` with the floor feet. -/
theorem Hyp1948.cyc_lowB :
    cycJ (innerC θ K) (fun t => innerC θ K t + mA0 θ K t • v (al θ t)) φ a =
      -∫ t in φ..a, (sin θ * armF θ K t * mA0 θ K t + mA0 θ K t ^ 2 / 2) := by
  have hb := H.b_lt
  have hab := H.hab
  rw [H.cycA (h := 0) (m := mA0 θ K) H.hφ H.hφa (by linarith) (fun t ht =>
      (H.diffA H.hφ (show a < θ by linarith) fun t ht =>
        H.diff_cornerH (H.Icc_sub H.hφ (show a < θ by linarith) ht)) t ht |>.neg)
    (fun t ht => by
      have := (H.sinA_pos (H.Icc_sub H.hφ (show a < θ by linarith) ht)).ne'
      unfold mA0; field_simp; ring),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- `I_{βD} = J(C_β[b, χ])` with the floor feet. -/
theorem Hyp1948.cyc_lowD :
    cycJ (innerC θ K) (fun t => innerC θ K t + mB0 θ K t • v (be t)) b χ =
      -∫ t in b..χ, (-(sin θ * armG θ K t * mB0 θ K t) + mB0 θ K t ^ 2 / 2) := by
  have ha := H.a_pos
  have hab := H.hab
  have hb0 : 0 < b := by linarith
  rw [H.cycB (h := 0) (m := mB0 θ K) hb0 H.hbχ H.hχ (H.diffB hb0 H.hχ fun t ht =>
      H.diff_cornerH (H.Icc_sub hb0 H.hχ ht))
    (fun t ht => by
      have := (H.sinB_pos (H.Icc_sub hb0 H.hχ ht)).ne'
      unfold mB0; field_simp; ring),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- `I_{αY} = J(C_α[a, b])` at the height `Y`. -/
theorem Hyp1948.cyc_upA (Y : ℝ) :
    cycJ (innerC θ K) (fun t => innerC θ K t + mAY θ K Y t • v (al θ t)) a b =
      -∫ t in a..b, (sin θ * armF θ K t * mAY θ K Y t + mAY θ K Y t ^ 2 / 2) := by
  have ha := H.a_pos
  have hb := H.b_lt
  rw [H.cycA (h := Y) (m := mAY θ K Y) ha H.hab.le hb (H.diffA ha hb fun t ht =>
      (differentiableAt_const Y).sub (H.diff_cornerH (H.Icc_sub ha hb ht)))
    (fun t ht => by
      have := (H.sinA_pos (H.Icc_sub ha hb ht)).ne'
      unfold mAY; field_simp; ring),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- `I_{βY} = J(C_β[a, b])` at the height `Y`. -/
theorem Hyp1948.cyc_upB (Y : ℝ) :
    cycJ (innerC θ K) (fun t => innerC θ K t + mBY θ K Y t • v (be t)) a b =
      -∫ t in a..b, (-(sin θ * armG θ K t * mBY θ K Y t) + mBY θ K Y t ^ 2 / 2) := by
  have ha := H.a_pos
  have hb := H.b_lt
  rw [H.cycB (h := Y) (m := mBY θ K Y) ha H.hab.le hb (H.diffB ha hb fun t ht =>
      (H.diff_cornerH (H.Icc_sub ha hb ht)).sub (differentiableAt_const Y))
    (fun t ht => by
      have := (H.sinB_pos (H.Icc_sub ha hb ht)).ne'
      unfold mBY; field_simp; ring),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- The additivity of `J(q|_I)` along the corner path. -/
theorem Hyp1948.curveJ_add {r s e : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hse : s ≤ e) (he : e < θ) :
    Acute.curveJ (innerC θ K) r e =
      Acute.curveJ (innerC θ K) r s + Acute.curveJ (innerC θ K) s e := by
  have hc : ContinuousOn (fun t => Acute.cross (innerC θ K t) (deriv (innerC θ K) t)) (Icc r e) := by
    have hcrc : Continuous fun p : ℝ² × ℝ² => Acute.cross p.1 p.2 := by
      unfold Acute.cross; fun_prop
    refine (hcrc.comp_continuousOn
      ((continuous_innerC_of H.reg.isCap).continuousOn.prodMk (H.contDq hr he))).congr ?_
    intro t ht
    simp only [Function.comp, (H.hasDerivAt_q (H.Icc_sub hr he ht)).deriv]
  unfold Acute.curveJ
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc le_rfl hse)).intervalIntegrable_of_Icc hrs)
    ((hc.mono (Icc_subset_Icc hrs le_rfl)).intervalIntegrable_of_Icc hse)]

end

end AngledSofa.Obtuse.PatternI
