import SofaProof.Paper.Ch16_L1621GSmooth
import SofaProof.FiveSofa.L1621Arm

/-!
# Lemma 16.2.1 at general lengths, part 2: the variational equations at fixed `(L, d)`

At fixed lengths `(L, d)` the arms of the moment solution are functions of the angle `θ`
(`a = −cos θ`, `s = sin θ`, `k = a/s`). We write `XA`, `YA1`, `YA2` for the first arm and for the
reflected arm before and after the cut, and `dXA`, `dYA1`, `dYA2` for their `θ`-partials at fixed
`x`. All derivatives here are in `θ`-units; the paper's dot is `∂_k = s² ∂_θ`.

* `var_eq`: a generic lemma. If `Y(θ, x)` and the right side `F(θ, x)` of its equation in `x` are
  `C¹`, then `∂_θ Y` solves the differentiated equation `(∂_θ Y)' = ∂_θ F`.
* `hasDerivAt_dXA_x`: `(∂_θ X)' = −k ∂_θ X + (a − X)/s²`.
* `hasDerivAt_dYA1_x`: `(∂_θ Y₁)' = k ∂_θ Y₁ + (Y₁ − a(1 + X)/2 − s ∂_θ X/2)/s²`.
* `hasDerivAt_dYA2_x`: `(∂_θ Y₂)' = k ∂_θ Y₂ + (Y₂ − a)/s²`.
* The boundary values: `dXA_zero` (`∂_θ X(0) = u̇`), `dYA1_zero` (`∂_θ Y₁(0) = v̇`),
  `dYA_junction` (`∂_θ Y₁(d) = ∂_θ Y₂(d)`), `dYA2_L` (`∂_θ Y₂(L) = V̇`).
* The moments: `dY_sine` (the sine moment of the variation vanishes) and `dY_cosine` (its cosine
  moment is `ṗ`, the `θ`-derivative of `p = s u`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1621G

open Real Set Filter Topology Metric intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.Paper.L1622 AngledSofa.ObtuseFive

/-! ## Partial derivatives of `C¹` functions of two variables -/

section Partial

variable {U : Set ℝ} {G : ℝ → ℝ → ℝ}

theorem pd_hasDerivAt (hU : IsOpen U) (hG : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => G w.1 w.2) (U ×ˢ univ))
    {θ : ℝ} (hθ : θ ∈ U) (x : ℝ) :
    HasDerivAt (fun t => G t x) (deriv (fun t => G t x) θ) θ := by
  have hd : DifferentiableAt ℝ (fun w : ℝ × ℝ => G w.1 w.2) (θ, x) :=
    (hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)).differentiableAt
      (by norm_num)
  exact (hd.comp θ (hasDerivAt_line_fst θ x).differentiableAt).hasDerivAt

theorem pd_continuousOn (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => G w.1 w.2) (U ×ˢ univ)) :
    ContinuousOn (fun w : ℝ × ℝ => deriv (fun t => G t w.2) w.1) (U ×ˢ univ) := by
  have hO := hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have h1 := hG.continuousOn_fderiv_of_isOpen hO le_rfl
  have h2 : ContinuousOn (fun w : ℝ × ℝ =>
      fderiv ℝ (fun w : ℝ × ℝ => G w.1 w.2) w (1, 0)) (U ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp_continuousOn h1
  refine h2.congr fun w hw => ?_
  have hd : DifferentiableAt ℝ (fun w : ℝ × ℝ => G w.1 w.2) (w.1, w.2) :=
    (hG.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)
  have := hd.hasFDerivAt.comp_hasDerivAt w.1 (hasDerivAt_line_fst w.1 w.2)
  exact this.deriv

theorem pd_continuous (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => G w.1 w.2) (U ×ˢ univ)) {θ : ℝ} (hθ : θ ∈ U) :
    Continuous fun x => deriv (fun t => G t x) θ := by
  have h := (pd_continuousOn hU hG).comp (continuousOn_const.prodMk continuousOn_id)
    (fun y (_ : y ∈ univ) => (⟨hθ, trivial⟩ : (θ, y) ∈ U ×ˢ (univ : Set ℝ)))
  simpa [continuousOn_univ, Function.comp_def] using h

theorem cont_of_cd {θ : ℝ} (hθ : θ ∈ U)
    (hG : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => G w.1 w.2) (U ×ˢ univ)) : Continuous (G θ) := by
  have h := hG.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    (fun y (_ : y ∈ univ) => (⟨hθ, trivial⟩ : (θ, y) ∈ U ×ˢ (univ : Set ℝ)))
  simpa [continuousOn_univ, Function.comp_def] using h

/-- Differentiating `∫ₐᵇ G(θ, x) w(x) dx` in `θ` under the integral sign. -/
theorem pd_integral (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => G w.1 w.2) (U ×ˢ univ)) {w : ℝ → ℝ}
    (hw : Continuous w) {θ : ℝ} (hθ : θ ∈ U) (a b : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, G t x * w x)
      (∫ x in a..b, deriv (fun t => G t x) θ * w x) θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  have hc : ContinuousOn (Function.uncurry fun t x => deriv (fun t => G t x) t * w x)
      (ball θ ε ×ˢ univ) :=
    ((pd_continuousOn hU hG).mul (hw.comp continuous_snd).continuousOn).mono
      fun q hq => ⟨hball hq.1, trivial⟩
  exact l1621_hasDerivAt_param (F := fun t x => G t x * w x)
    (F' := fun t x => deriv (fun t => G t x) t * w x) hε
    (fun t ht y => (pd_hasDerivAt hU hG (hball ht) y).mul_const _)
    (fun t ht => (cont_of_cd (hball ht) hG).mul hw) hc

/-- **The variational equation**: if `∂_x Y = F` with `Y`, `F` both `C¹` in `(θ, x)`, then
`∂_x ∂_θ Y = ∂_θ F`. -/
theorem var_eq (hU : IsOpen U) {Y F : ℝ → ℝ → ℝ}
    (hY : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => Y w.1 w.2) (U ×ˢ univ))
    (hF : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => F w.1 w.2) (U ×ˢ univ))
    (hx : ∀ θ ∈ U, ∀ x, HasDerivAt (Y θ) (F θ x) x) {θ : ℝ} (hθ : θ ∈ U) (x : ℝ) :
    HasDerivAt (fun x => deriv (fun t => Y t x) θ) (deriv (fun t => F t x) θ) x := by
  have hint : ∀ t ∈ U, ∀ x, Y t x = Y t 0 + ∫ y in (0 : ℝ)..x, F t y * 1 := by
    intro t ht x
    have hc := cont_of_cd ht hF
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Y t) (f' := F t) (a := 0)
      (b := x) (fun y _ => hx t ht y) (hc.intervalIntegrable _ _)
    simp only [mul_one, h]; ring
  have hform : ∀ x, deriv (fun t => Y t x) θ =
      deriv (fun t => Y t 0) θ + ∫ y in (0 : ℝ)..x, deriv (fun t => F t y) θ * 1 := by
    intro x
    have h1 := (pd_hasDerivAt hU hY hθ 0).add (pd_integral hU hF (w := fun _ => (1 : ℝ)) continuous_const hθ 0 x)
    have hev : (fun t => Y t 0 + ∫ y in (0 : ℝ)..x, F t y * 1) =ᶠ[𝓝 θ] fun t => Y t x := by
      filter_upwards [hU.mem_nhds hθ] with t ht
      exact (hint t ht x).symm
    exact ((h1.congr_of_eventuallyEq hev.symm).unique (pd_hasDerivAt hU hY hθ x)).symm
  have hc : Continuous fun y => deriv (fun t => F t y) θ * 1 :=
    (pd_continuous hU hF hθ).mul continuous_const
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (deriv (fun t => Y t 0) θ)
  rw [show (fun x => deriv (fun t => Y t x) θ) = fun x =>
    deriv (fun t => Y t 0) θ + ∫ y in (0 : ℝ)..x, deriv (fun t => F t y) θ * 1 from funext hform]
  simpa using h

end Partial

/-! ## The arms at fixed lengths as functions of the angle -/

variable {L d : ℝ}

/-- The angles `θ ∈ (0, π)` at which the denominator `s D∗` does not vanish (an open set). -/
def Ud (L d : ℝ) : Set ℝ := {θ | (θ, d) ∈ UL L}

theorem isOpen_Ud (hL : 0 < L) (hLπ : L ≤ π) : IsOpen (Ud L d) :=
  (isOpen_UL hL hLπ).preimage (continuous_id.prodMk continuous_const)

theorem sin_pos_Ud {θ : ℝ} (hθ : θ ∈ Ud L d) : 0 < sin θ :=
  sin_pos_W0 (q := (θ, d)) (UL_sub (L := L) hθ)

theorem Mden_ne_Ud {θ : ℝ} (hθ : θ ∈ Ud L d) : Mden (-cos θ) (sin θ) L d ≠ 0 := hθ.2

/-- The first arm `X(x)` at the angle `θ`. -/
def XA (L d θ x : ℝ) : ℝ := Xs (-cos θ) (sin θ) L d x

/-- The reflected arm before the cut. -/
def YA1 (L d θ x : ℝ) : ℝ := Y1 (-cos θ) (sin θ) L d x

/-- The reflected arm after the cut. -/
def YA2 (L d θ x : ℝ) : ℝ := Y2 (-cos θ) (sin θ) L d x

/-- The initial value `u` as a function of the angle. -/
def uT (L d θ : ℝ) : ℝ := uSol (-cos θ) (sin θ) L d

/-- The initial height `v` as a function of the angle. -/
def vT (L d θ : ℝ) : ℝ := vSol (-cos θ) (sin θ) L d

/-- The final height `V` as a function of the angle. -/
def VT (L d θ : ℝ) : ℝ := VSol (-cos θ) (sin θ) L d

/-- The initial moment `p = s u` as a function of the angle. -/
def pT (L d θ : ℝ) : ℝ := sin θ * uSol (-cos θ) (sin θ) L d

/-- `θ`-partials of the arms at fixed `x`. -/
def dXA (L d θ x : ℝ) : ℝ := deriv (fun t => XA L d t x) θ

def dYA1 (L d θ x : ℝ) : ℝ := deriv (fun t => YA1 L d t x) θ

def dYA2 (L d θ x : ℝ) : ℝ := deriv (fun t => YA2 L d t x) θ

theorem mapsTo_line : ∀ w ∈ Ud L d ×ˢ (univ : Set ℝ), (((w.1, d), w.2) : (ℝ × ℝ) × ℝ) ∈ UL1 L :=
  fun w hw => ⟨hw.1, trivial⟩

theorem cd_line : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => (((w.1, d), w.2) : (ℝ × ℝ) × ℝ))
    (Ud L d ×ˢ univ) := by
  exact ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn

theorem cdXA (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => XA L d w.1 w.2) (Ud L d ×ˢ univ) :=
  by
    have h := (cd_Xs (L := L) hL hLπ).comp (cd_line (L := L) (d := d)) mapsTo_line
    exact h

theorem cdYA1 (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => YA1 L d w.1 w.2) (Ud L d ×ˢ univ) :=
  by
    have h := (cd_Y1 (L := L) hL hLπ).comp (cd_line (L := L) (d := d)) mapsTo_line
    exact h

theorem cdYA2 (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => YA2 L d w.1 w.2) (Ud L d ×ˢ univ) :=
  by
    have h := (cd_Y2 (L := L) hL hLπ).comp (cd_line (L := L) (d := d)) mapsTo_line
    exact h

theorem cd_T {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (UL L)) :
    ContDiffOn ℝ 1 (fun θ => f (θ, d)) (Ud L d) :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ h => h

theorem hasDerivAt_T {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hLπ : L ≤ π)
    (hf : ContDiffOn ℝ 1 f (UL L)) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    HasDerivAt (fun θ => f (θ, d)) (deriv (fun θ => f (θ, d)) θ) θ :=
  (((cd_T hf).contDiffAt ((isOpen_Ud hL hLπ).mem_nhds hθ)).differentiableAt
    (by norm_num)).hasDerivAt

theorem hasDerivAt_uT (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    HasDerivAt (uT L d) (deriv (uT L d) θ) θ :=
  hasDerivAt_T (f := fun q : ℝ × ℝ => uSol (-cos q.1) (sin q.1) L q.2) hL hLπ
    (cd_uSol hL hLπ) hθ

theorem hasDerivAt_vT (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    HasDerivAt (vT L d) (deriv (vT L d) θ) θ :=
  hasDerivAt_T (f := fun q : ℝ × ℝ => vSol (-cos q.1) (sin q.1) L q.2) hL hLπ
    (cd_vSol hL hLπ) hθ

theorem hasDerivAt_VT (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    HasDerivAt (VT L d) (deriv (VT L d) θ) θ :=
  hasDerivAt_T (f := fun q : ℝ × ℝ => VSol (-cos q.1) (sin q.1) L q.2) hL hLπ
    (cd_VSol hL hLπ) hθ

theorem hasDerivAt_pT (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    HasDerivAt (pT L d) (cos θ * uT L d θ + sin θ * deriv (uT L d) θ) θ :=
  (hasDerivAt_sin θ).mul (hasDerivAt_uT hL hLπ hθ)

/-! ### The equations in `x` -/

theorem hasDerivAt_XA_x {θ : ℝ} (hs : sin θ ≠ 0) (x : ℝ) :
    HasDerivAt (XA L d θ) ((1 - -cos θ * XA L d θ x) / sin θ) x :=
  hasDerivAt_Xu hs _ x

theorem hasDerivAt_YA1_x {θ : ℝ} (hs : sin θ ≠ 0) (x : ℝ) :
    HasDerivAt (YA1 L d θ) ((-cos θ * YA1 L d θ x - (1 + XA L d θ x) / 2) / sin θ) x :=
  hasDerivAt_Y1 hs x

theorem hasDerivAt_YA2_x {θ : ℝ} (hs : sin θ ≠ 0) (x : ℝ) :
    HasDerivAt (YA2 L d θ) ((-cos θ * YA2 L d θ x - 1) / sin θ) x :=
  hasDerivAt_Y2 hs x

theorem hasDerivAt_dXA (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (fun t => XA L d t x) (dXA L d θ x) θ :=
  pd_hasDerivAt (G := XA L d) (isOpen_Ud hL hLπ) (cdXA hL hLπ) hθ x

theorem hasDerivAt_dYA1 (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (fun t => YA1 L d t x) (dYA1 L d θ x) θ :=
  pd_hasDerivAt (G := YA1 L d) (isOpen_Ud hL hLπ) (cdYA1 hL hLπ) hθ x

theorem hasDerivAt_dYA2 (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (fun t => YA2 L d t x) (dYA2 L d θ x) θ :=
  pd_hasDerivAt (G := YA2 L d) (isOpen_Ud hL hLπ) (cdYA2 hL hLπ) hθ x

theorem cd_sinU (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => sin w.1) (Ud L d ×ˢ univ) :=
  Real.contDiff_sin.comp_contDiffOn contDiffOn_fst

theorem cd_cosU :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => cos w.1) (Ud L d ×ˢ univ) :=
  Real.contDiff_cos.comp_contDiffOn contDiffOn_fst

theorem sin_ne_U : ∀ w ∈ Ud L d ×ˢ (univ : Set ℝ), sin w.1 ≠ 0 := fun w hw =>
  (sin_pos_Ud hw.1).ne'

/-- **The variational equation for `X`**: `(∂_θ X)' = −k ∂_θ X + (a − X)/s²`. -/
theorem hasDerivAt_dXA_x (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (dXA L d θ)
      (-(-cos θ / sin θ) * dXA L d θ x + (-cos θ - XA L d θ x) / sin θ ^ 2) x := by
  have hU := isOpen_Ud (d := d) hL hLπ
  have hF : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => (1 - -cos w.1 * XA L d w.1 w.2) / sin w.1)
      (Ud L d ×ˢ univ) :=
    (contDiffOn_const.sub (cd_cosU.neg.mul (cdXA hL hLπ))).div (cd_sinU hL hLπ) sin_ne_U
  have h := var_eq hU (cdXA hL hLπ) hF (fun t ht x => hasDerivAt_XA_x (sin_pos_Ud ht).ne' x) hθ x
  have hs := (sin_pos_Ud hθ).ne'
  have hd : HasDerivAt (fun t => (1 - -cos t * XA L d t x) / sin t)
      (((-(sin θ * XA L d θ x + -cos θ * dXA L d θ x)) * sin θ -
        (1 - -cos θ * XA L d θ x) * cos θ) / sin θ ^ 2) θ := by
    have h1 : HasDerivAt (fun t => -cos t) (sin θ) θ :=
      (hasDerivAt_cos θ).neg.congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_dXA hL hLπ hθ x)).const_sub 1).div (hasDerivAt_sin θ) hs
  rw [hd.deriv] at h
  refine h.congr_deriv ?_
  have := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-XA L d θ x) * this

/-- **The variational equation for `Y` before the cut**:
`(∂_θ Y₁)' = k ∂_θ Y₁ + (Y₁ − a(1 + X)/2 − s ∂_θ X/2)/s²`. -/
theorem hasDerivAt_dYA1_x (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (dYA1 L d θ)
      (-cos θ / sin θ * dYA1 L d θ x +
        (YA1 L d θ x - -cos θ * (1 + XA L d θ x) / 2 - sin θ * dXA L d θ x / 2) / sin θ ^ 2) x := by
  have hU := isOpen_Ud (d := d) hL hLπ
  have hF : ContDiffOn ℝ 1 (fun w : ℝ × ℝ =>
      (-cos w.1 * YA1 L d w.1 w.2 - (1 + XA L d w.1 w.2) / 2) / sin w.1) (Ud L d ×ˢ univ) :=
    ((cd_cosU.neg.mul (cdYA1 hL hLπ)).sub ((contDiffOn_const.add (cdXA hL hLπ)).div_const 2)).div
      (cd_sinU hL hLπ) sin_ne_U
  have h := var_eq hU (cdYA1 hL hLπ) hF
    (fun t ht x => hasDerivAt_YA1_x (sin_pos_Ud ht).ne' x) hθ x
  have hs := (sin_pos_Ud hθ).ne'
  have hd : HasDerivAt (fun t => (-cos t * YA1 L d t x - (1 + XA L d t x) / 2) / sin t)
      (((sin θ * YA1 L d θ x + -cos θ * dYA1 L d θ x - dXA L d θ x / 2) * sin θ -
        (-cos θ * YA1 L d θ x - (1 + XA L d θ x) / 2) * cos θ) / sin θ ^ 2) θ := by
    have h1 : HasDerivAt (fun t => -cos t) (sin θ) θ :=
      (hasDerivAt_cos θ).neg.congr_deriv (by ring)
    refine (((h1.mul (hasDerivAt_dYA1 hL hLπ hθ x)).sub
      (((hasDerivAt_dXA hL hLπ hθ x).const_add 1).div_const 2)).div (hasDerivAt_sin θ)
      hs).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
  rw [hd.deriv] at h
  refine h.congr_deriv ?_
  have := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (2 * YA1 L d θ x) * this

/-- **The variational equation for `Y` after the cut**: `(∂_θ Y₂)' = k ∂_θ Y₂ + (Y₂ − a)/s²`. -/
theorem hasDerivAt_dYA2_x (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (dYA2 L d θ)
      (-cos θ / sin θ * dYA2 L d θ x + (YA2 L d θ x - -cos θ) / sin θ ^ 2) x := by
  have hU := isOpen_Ud (d := d) hL hLπ
  have hF : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => (-cos w.1 * YA2 L d w.1 w.2 - 1) / sin w.1)
      (Ud L d ×ˢ univ) :=
    ((cd_cosU.neg.mul (cdYA2 hL hLπ)).sub contDiffOn_const).div (cd_sinU hL hLπ) sin_ne_U
  have h := var_eq hU (cdYA2 hL hLπ) hF
    (fun t ht x => hasDerivAt_YA2_x (sin_pos_Ud ht).ne' x) hθ x
  have hs := (sin_pos_Ud hθ).ne'
  have hd : HasDerivAt (fun t => (-cos t * YA2 L d t x - 1) / sin t)
      (((sin θ * YA2 L d θ x + -cos θ * dYA2 L d θ x) * sin θ -
        (-cos θ * YA2 L d θ x - 1) * cos θ) / sin θ ^ 2) θ := by
    have h1 : HasDerivAt (fun t => -cos t) (sin θ) θ :=
      (hasDerivAt_cos θ).neg.congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_dYA2 hL hLπ hθ x)).sub_const 1).div (hasDerivAt_sin θ) hs
  rw [hd.deriv] at h
  refine h.congr_deriv ?_
  have := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (YA2 L d θ x) * this

/-! ### Boundary values -/

theorem dXA_zero {θ : ℝ} : dXA L d θ 0 = deriv (uT L d) θ := by
  have e : (fun t => XA L d t 0) = uT L d := funext fun t => Xu_zero _ _ _
  simp only [dXA, e]

theorem dYA1_zero {θ : ℝ} : dYA1 L d θ 0 = deriv (vT L d) θ := by
  have e : (fun t => YA1 L d t 0) = vT L d := funext fun t => Y1_zero _ _ _ _
  simp only [dYA1, e]

theorem dYA_junction {θ : ℝ} : dYA1 L d θ d = dYA2 L d θ d := by
  have e : (fun t => YA1 L d t d) = fun t => YA2 L d t d := funext fun t => junction_Y _ _ _ _
  simp only [dYA1, dYA2, e]

theorem dYA2_L (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    dYA2 L d θ L = deriv (VT L d) θ := by
  have hev : (fun t => YA2 L d t L) =ᶠ[𝓝 θ] VT L d := by
    filter_upwards [(isOpen_Ud hL hLπ).mem_nhds hθ] with t ht
    exact (sol_moments (sin_pos_Ud ht).ne' (Mden_ne_Ud ht) (Sk_pos _ hL hLπ).ne').2.2
  simp only [dYA2, hev.deriv_eq]

/-! ### The moments of the variation -/

theorem moment_deriv (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) {w : ℝ → ℝ}
    (hw : Continuous w) :
    HasDerivAt (fun t => (∫ x in (0 : ℝ)..d, (YA1 L d t x - 1) * w x) +
        ∫ x in d..L, (YA2 L d t x - 1) * w x)
      ((∫ x in (0 : ℝ)..d, dYA1 L d θ x * w x) + ∫ x in d..L, dYA2 L d θ x * w x) θ := by
  have hU := isOpen_Ud (d := d) hL hLπ
  have h1 : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => YA1 L d w.1 w.2 - 1) (Ud L d ×ˢ univ) :=
    (cdYA1 hL hLπ).sub contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => YA2 L d w.1 w.2 - 1) (Ud L d ×ˢ univ) :=
    (cdYA2 hL hLπ).sub contDiffOn_const
  have e1 : ∀ x, deriv (fun t => YA1 L d t x - 1) θ = dYA1 L d θ x := fun x =>
    ((hasDerivAt_dYA1 hL hLπ hθ x).sub_const 1).deriv
  have e2 : ∀ x, deriv (fun t => YA2 L d t x - 1) θ = dYA2 L d θ x := fun x =>
    ((hasDerivAt_dYA2 hL hLπ hθ x).sub_const 1).deriv
  have := (pd_integral (G := fun t x => YA1 L d t x - 1) hU h1 hw hθ 0 d).add
    (pd_integral (G := fun t x => YA2 L d t x - 1) hU h2 hw hθ d L)
  have e1' : (fun x => deriv (fun t => YA1 L d t x - 1) θ * w x) = fun x => dYA1 L d θ x * w x :=
    funext fun x => by rw [e1]
  have e2' : (fun x => deriv (fun t => YA2 L d t x - 1) θ * w x) = fun x => dYA2 L d θ x * w x :=
    funext fun x => by rw [e2]
  rw [e1', e2'] at this
  exact this

/-- **The sine moment of the variation vanishes.** -/
theorem dY_sine (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    (∫ x in (0 : ℝ)..d, dYA1 L d θ x * sin x) + ∫ x in d..L, dYA2 L d θ x * sin x = 0 := by
  have h := moment_deriv hL hLπ hθ continuous_sin
  have hev : (fun t => (∫ x in (0 : ℝ)..d, (YA1 L d t x - 1) * sin x) +
      ∫ x in d..L, (YA2 L d t x - 1) * sin x) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_Ud hL hLπ).mem_nhds hθ] with t ht
    exact (sol_moments (sin_pos_Ud ht).ne' (Mden_ne_Ud ht) (Sk_pos _ hL hLπ).ne').1
  exact (h.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const θ 0)

/-- **The cosine moment of the variation is `ṗ`.** -/
theorem dY_cosine (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) :
    (∫ x in (0 : ℝ)..d, dYA1 L d θ x * cos x) + ∫ x in d..L, dYA2 L d θ x * cos x =
      cos θ * uT L d θ + sin θ * deriv (uT L d) θ := by
  have h := moment_deriv hL hLπ hθ continuous_cos
  have hev : (fun t => (∫ x in (0 : ℝ)..d, (YA1 L d t x - 1) * cos x) +
      ∫ x in d..L, (YA2 L d t x - 1) * cos x) =ᶠ[𝓝 θ] pT L d := by
    filter_upwards [(isOpen_Ud hL hLπ).mem_nhds hθ] with t ht
    exact (sol_moments (sin_pos_Ud ht).ne' (Mden_ne_Ud ht) (Sk_pos _ hL hLπ).ne').2.1
  exact (h.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_pT hL hLπ hθ)

end AngledSofa.Paper.L1621G
