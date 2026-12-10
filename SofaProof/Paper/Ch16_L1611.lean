import SofaProof.Paper.Ch16L1622Sol
import SofaProof.FiveSofa.MomentsBridge
import SofaProof.ObtuseFive.Centered
import SofaProof.ObtuseFive.SharpTheta2

/-!
# Lemma 16.1.1 (The arms at prescribed lengths), as printed

For `0 < L ≤ θ₂` and `0 ≤ d ≤ min(L, H_max)` the moment equations determine `u, v` uniquely,
with a nonsingular coefficient matrix. We have `u > 0`, `v > 1 > V` and `Y(x) ≥ V`.

Setting (Section 16.1): `θ ∈ [π/2, θ₂]`, `a = |c| = −cos θ`, `s = sin θ`, `k = a/s`,
`r = 1/s`, `H_max = θ₂/2`. On `[0, L]` the arms are `X' = r − kX`, `X(0) = u`, and
`Y' = kY − rH` with `H = (1 + X)/2` before the cut `d` and `H = 1` after it, `Y(0) = v`; the
reflected arm is `Y = pw d Y₁ Y₂` (`Y₁` on `[0, d]`, `Y₂` on `[d, L]`, continuous at `d`), and
`V = Y(L)`. The moment equations are `∫₀^L (Y − 1) sin x = 0` and `∫₀^L (Y − 1) cos x = s u`
(`MomentSol`).

The coefficient matrix: with the forcing of `y = Y − 1` affine in `u`, the sine moment fixes
`v` given `u` (`vSol`), and the cosine moment becomes `s D_∗ u = −∫ K^k f_∗|_{u=0}` (16.6). The
system is therefore triangular with diagonal `(1, s D_∗)`, and it is nonsingular exactly when
`D_∗ ≠ 0`; here `D_∗ > 0` (`Dstar_pos`, from `∫₀^d K^k e^{-kt} ≤ d²/2` and `d < 1`,
`2 s² > 1`).

The repository's earlier forms `Paper.L1622.Prm.setup`, `Prm.unique`, `Prm.uSol_pos` assume
`L ≤ 0.966`; here `L ≤ θ₂ < 2` as printed (`PrmW`), and the cut is bounded by `H_max < 0.966`.

## Main results

* `L1611.MomentSol`: the arm equations and the moment equations at prescribed `(L, d)`.
* `L1611.PrmW.Dstar_pos`, `PrmW.sol`, `PrmW.unique`, `PrmW.signs`.
* `L1611.lemma_16_1_1`: **Lemma 16.1.1**.
-/

noncomputable section

namespace AngledSofa.Paper.L1611

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622

/-- The arm equations and the moment equations at prescribed lengths `(L, d)`, with initial
value `u = X(0)` of the first arm (the initial value of the reflected arm is `v = Y₁(0)`). -/
structure MomentSol (a s L d u : ℝ) (X Y₁ Y₂ : ℝ → ℝ) : Prop where
  X_zero : X 0 = u
  hX : ∀ x, HasDerivAt X ((1 - a * X x) / s) x
  hY₁ : ∀ x, HasDerivAt Y₁ ((a * Y₁ x - (1 + X x) / 2) / s) x
  hY₂ : ∀ x, HasDerivAt Y₂ ((a * Y₂ x - 1) / s) x
  junction : Y₁ d = Y₂ d
  sine : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x = 0
  cosine : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * cos x = s * u

/-- The standing hypotheses of Lemma 16.1.1 in the variables `a = |c|`, `s`, `L`, `d`:
`s² + a² = 1`, `0 ≤ a < 7/20`, `0 < L < 2`, `0 ≤ d ≤ L` and `d ≤ 0.966`. On `[π/2, θ₂]` with
`L ≤ θ₂` and `d ≤ H_max = θ₂/2` these hold (`prmW_of`). -/
structure PrmW (a s L d : ℝ) : Prop where
  s_pos : 0 < s
  sa : s ^ 2 + a ^ 2 = 1
  a_nonneg : 0 ≤ a
  a_lt : a < 7 / 20
  L_pos : 0 < L
  L_lt : L < 2
  d_nonneg : 0 ≤ d
  d_le : d ≤ L
  d_le' : d ≤ 0.966

namespace PrmW

variable {a s L d : ℝ} (h : PrmW a s L d)
include h

theorem s_ne : s ≠ 0 := h.s_pos.ne'

theorem s_ge : 0.93 ≤ s := by
  have := h.sa; have := h.a_lt; have := h.a_nonneg; have := h.s_pos
  nlinarith

theorem L_lt_pi : L < π := by linarith [h.L_lt, pi_gt_three]

theorem k_nonneg : 0 ≤ a / s := div_nonneg h.a_nonneg h.s_pos.le

theorem Sk_ne : Sk (a / s) L ≠ 0 := (Sk_pos _ h.L_pos h.L_lt_pi.le).ne'

theorem dmem : d ∈ Icc 0 L := ⟨h.d_nonneg, h.d_le⟩

theorem Kk_nonneg {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ Kk (a / s) L x := by
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e, Kk_zero]
  rcases eq_or_lt_of_le hx.2 with e' | e'
  · rw [e', Kk_self _ h.Sk_ne]
  exact (Kk_pos _ h.L_pos h.L_lt_pi ⟨e, e'⟩).le

theorem ee_le_one {x : ℝ} (hx : 0 ≤ x) : ee a s x ≤ 1 := by
  unfold ee; rw [exp_le_one_iff]; nlinarith [h.k_nonneg]

theorem Kee_le {x : ℝ} (hx : x ∈ Icc 0 L) : Kk (a / s) L x * ee a s x ≤ x := by
  have h1 := Kk_le_sin (a / s) h.L_pos h.L_lt_pi.le hx.1 hx.2
  have h2 := sin_le hx.1
  have h3 := h.ee_le_one hx.1
  have h4 := h.Kk_nonneg hx
  have h5 := ee_pos a s x
  nlinarith

/-- `∫₀^d K^k e^{-kt} dt ≤ d²/2`. -/
theorem int_Kee_le : ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x ≤ d ^ 2 / 2 := by
  have hc := contKk (a / s) L
  have := integral_mono_on (μ := MeasureTheory.volume) (f := fun x => Kk (a / s) L x * ee a s x)
    (g := fun x => x) h.d_nonneg
    ((hc.mul (continuous_ee a s)).intervalIntegrable 0 d) (continuous_id.intervalIntegrable 0 d)
    fun x hx => h.Kee_le ⟨hx.1, hx.2.trans h.d_le⟩
  rw [integral_id] at this
  linarith

theorem int_Kee_nonneg : 0 ≤ ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x :=
  integral_nonneg h.d_nonneg fun x hx =>
    mul_nonneg (h.Kk_nonneg ⟨hx.1, hx.2.trans h.d_le⟩) (ee_pos a s x).le

theorem Mden_pos : 0 < Mden a s L d := by
  have := h.int_Kee_le
  have := h.s_ge; have hs := h.s_pos
  have hd2 : d ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ h.d_nonneg h.d_le' 2
  have h1 : 2 * s ^ 2 - d ^ 2 / 2 ≤ 2 * s * Mden a s L d := by
    unfold Mden
    field_simp
    linarith
  have : 0 < 2 * s * Mden a s L d := by nlinarith
  exact pos_of_mul_pos_right this (by positivity)

theorem Mden_eq : Mden a s L d = s * Dstar a s L d := by
  unfold Mden Dstar
  have := h.s_ne
  field_simp

/-- **Nonsingularity**: `D_∗ > 0`. -/
theorem Dstar_pos : 0 < Dstar a s L d := by
  have h1 := h.Mden_pos
  rw [h.Mden_eq] at h1
  exact pos_of_mul_pos_right h1 h.s_pos.le

/-- `1 − D_∗ = (r²/2) ∫₀^d K^k e^{-kt} ≥ 0`, so `0 < D_∗ ≤ 1`. -/
theorem Dstar_le_one : Dstar a s L d ≤ 1 := by
  unfold Dstar
  have := h.int_Kee_nonneg
  have : 0 ≤ 1 / (2 * s ^ 2) := by have := h.s_pos; positivity
  nlinarith

theorem int_K_pos : 0 < ∫ x in (0 : ℝ)..L, Kk (a / s) L x :=
  intervalIntegral_pos_of_pos_on ((contKk (a / s) L).intervalIntegrable _ _)
    (fun _ hx => Kk_pos _ h.L_pos h.L_lt_pi hx) h.L_pos

/-- The numerator of (16.6) is positive. -/
theorem num_pos : 0 < -Rsp a s L (Kk (a / s) L) d 0 := by
  have hs := h.s_pos
  have hc := contKk (a / s) L
  have hX := continuous_X0 (a := a) h.s_ne
  set c := (1 - 2 * a) / (2 * s) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; have := h.a_lt; apply div_pos <;> linarith
  have e1 : c * ∫ x in (0 : ℝ)..d, Kk (a / s) L x ≤
      -∫ x in (0 : ℝ)..d, Kk (a / s) L x * g₁ a s x := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_on h.d_nonneg ((hc.const_mul _).intervalIntegrable _ _)
      ((by unfold g₁; fun_prop : Continuous fun x => -(Kk (a / s) L x * g₁ a s x)).intervalIntegrable _ _)
      fun x hx => ?_
    have hK := h.Kk_nonneg ⟨hx.1, hx.2.trans h.d_le⟩
    have hX0 := X0_nonneg (a := a) hs hx.1
    have : c ≤ -g₁ a s x := by
      rw [hcdef]; unfold g₁
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    nlinarith
  have e2 : c * ∫ x in d..L, Kk (a / s) L x ≤ -∫ x in d..L, Kk (a / s) L x * (a / s - 1 / s) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_on h.d_le ((hc.const_mul _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => -(Kk (a / s) L x * (a / s - 1 / s))).intervalIntegrable _ _)
      fun x hx => ?_
    have hK := h.Kk_nonneg ⟨h.d_nonneg.trans hx.1, hx.2⟩
    have : c ≤ -(a / s - 1 / s) := by
      rw [hcdef, div_le_iff₀ (by positivity)]
      field_simp
      linarith [h.a_nonneg]
    nlinarith
  have e3 : (∫ x in (0 : ℝ)..d, Kk (a / s) L x) + ∫ x in d..L, Kk (a / s) L x =
      ∫ x in (0 : ℝ)..L, Kk (a / s) L x :=
    integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have := mul_pos hc0 h.int_K_pos
  unfold Rsp
  simp only [zero_div, zero_mul, sub_zero]
  nlinarith

theorem uSol_pos : 0 < uSol a s L d := div_pos h.num_pos h.Mden_pos

/-- **Existence**: the arms built from `u = uSol`, `v = vSol` solve the moment equations. -/
theorem sol : MomentSol a s L d (uSol a s L d) (Xs a s L d) (Y1 a s L d) (Y2 a s L d) := by
  obtain ⟨hsine, hcos, -⟩ := sol_moments (L := L) (d := d) h.s_ne h.Mden_pos.ne' h.Sk_ne
  have hY1 : Continuous (Y1 a s L d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Y1 h.s_ne x).continuousAt
  have hY2 : Continuous (Y2 a s L d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Y2 h.s_ne x).continuousAt
  exact
    { X_zero := Xu_zero _ _ _
      hX := fun x => hasDerivAt_Xu h.s_ne _ x
      hY₁ := fun x => hasDerivAt_Y1 h.s_ne x
      hY₂ := fun x => hasDerivAt_Y2 h.s_ne x
      junction := junction_Y _ _ _ _
      sine := by
        rw [pw_split h.d_nonneg h.d_le hY1 hY2 continuous_sin (junction_Y _ _ _ _)]
        exact hsine
      cosine := by
        rw [pw_split h.d_nonneg h.d_le hY1 hY2 continuous_cos (junction_Y _ _ _ _)]
        exact hcos }

omit h in
/-- The first arm of any solution is `Xu u`. -/
theorem X_eq {u : ℝ} (hs : s ≠ 0) {X : ℝ → ℝ} (hX0 : X 0 = u)
    (hX : ∀ x, HasDerivAt X ((1 - a * X x) / s) x) : X = Xu a s u := by
  set D : ℝ → ℝ := fun x => exp (a / s * x) * (X x - Xu a s u x) with hD
  have hDd : ∀ x, HasDerivAt D 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (a / s * x)) (exp (a / s * x) * (a / s * 1)) x :=
      ((hasDerivAt_id x).const_mul _).exp
    refine (h1.mul ((hX x).sub (hasDerivAt_Xu hs u x))).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp; ring
  have hc : ∀ x, D x = D 0 := fun x =>
    is_const_of_deriv_eq_zero (fun x => (hDd x).differentiableAt) (fun x => (hDd x).deriv) x 0
  funext x
  have h0 : D 0 = 0 := by simp [hD, hX0, Xu_zero]
  have := hc x
  rw [h0, hD] at this
  have := (mul_eq_zero.mp this).resolve_left (exp_pos _).ne'
  linarith

/-- **Uniqueness**: the moment equations determine `u` and `v` (and the final value `V`). -/
theorem unique {u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (hm : MomentSol a s L d u X Y₁ Y₂) :
    u = uSol a s L d ∧ Y₁ 0 = vSol a s L d ∧ pw d Y₁ Y₂ L = VSol a s L d := by
  have hs := h.s_ne
  have hd : d ∈ Icc 0 L := h.dmem
  have hXe := X_eq hs hm.X_zero hm.hX
  have hY₁ := hm.hY₁
  rw [hXe] at hY₁
  have hY₂ := hm.hY₂
  have hj := hm.junction
  have hsine := hm.sine
  have hcos := hm.cosine
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.mpr fun x => (hY₁ x).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.mpr fun x => (hY₂ x).continuousAt
  rw [pw_split hd.1 hd.2 hY₁c hY₂c continuous_sin hj] at hsine
  rw [pw_split hd.1 hd.2 hY₁c hY₂c continuous_cos hj] at hcos
  have hy₁ : ∀ x, HasDerivAt (fun x => Y₁ x - 1)
      (a / s * (Y₁ x - 1) + (a / s - (1 + Xu a s u x) / (2 * s))) x :=
    fun x => ((hY₁ x).sub_const 1).congr_deriv (by field_simp; ring)
  have hy₂ : ∀ x, HasDerivAt (fun x => Y₂ x - 1) (a / s * (Y₂ x - 1) + (a / s - 1 / s)) x :=
    fun x => ((hY₂ x).sub_const 1).congr_deriv (by field_simp; ring)
  have hF₁ : Continuous fun x => a / s - (1 + Xu a s u x) / (2 * s) := by
    have := continuous_Xu (a := a) hs u; fun_prop
  have hF₂ : Continuous fun _ : ℝ => a / s - 1 / s := continuous_const
  have hj' : Y₁ d - 1 = Y₂ d - 1 := by rw [hj]
  have iW := pw_identity (L := L) (α := 0) (β := -(1 / Sk (a / s) L)) (hasDerivAt_Wk (a / s) L)
    (fun x => by ring) hy₁ hy₂ hF₁ hF₂ hj'
  have iK := pw_identity (L := L) (α := 1)
    (β := a / s - sin L * exp (a / s * L) / Sk (a / s) L) (hasDerivAt_Kk (a / s) L)
    (fun x => by ring) hy₁ hy₂ hF₁ hF₂ hj'
  have iP := pw_identity (L := L) (α := 0) (β := exp (a / s * L) / Sk (a / s) L)
    (hasDerivAt_Pk (a / s) L) (fun x => by ring) hy₁ hy₂ hF₁ hF₂ hj'
  rw [Rsp_eq hs (contWk _ L), Wk_self, Wk_zero _ h.Sk_ne, hsine] at iW
  rw [Rsp_eq hs (contKk _ L), Kk_self _ h.Sk_ne, Kk_zero, hsine, hcos] at iK
  rw [Rsp_eq hs (contPk _ L), Pk_self _ h.Sk_ne, Pk_zero, hsine] at iP
  have hu : u = uSol a s L d := by
    have hM := h.Mden_pos.ne'
    rw [Rsp_sub] at iK
    unfold uSol
    rw [eq_div_iff hM]
    unfold Mden
    linear_combination iK
  subst hu
  refine ⟨rfl, ?_, ?_⟩
  · unfold vSol; linarith
  · have e : pw d Y₁ Y₂ L = Y₂ L := by
      rcases eq_or_lt_of_le hd.2 with e | e
      · subst e; simp [pw, hj]
      · simp [pw, not_le.mpr e]
    rw [e]; unfold VSol; linarith

/-! ### The signs of a solution -/

section Signs

variable {u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (hm : MomentSol a s L d u X Y₁ Y₂)
include hm

theorem u_pos : 0 < u := by rw [(h.unique hm).1]; exact h.uSol_pos

theorem X_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ X x := by
  rw [X_eq h.s_ne hm.X_zero hm.hX]
  unfold Xu
  have := ee_pos a s x
  have := X0_nonneg (a := a) h.s_pos hx
  have := (h.u_pos hm).le
  positivity

omit h in
theorem pw_of_ge' {x : ℝ} (hx : d ≤ x) : pw d Y₁ Y₂ x = Y₂ x := by
  rcases eq_or_lt_of_le hx with e | e
  · rw [← e]; simp [pw, hm.junction]
  · simp [pw, not_le.mpr e]

omit h in
theorem cont_pw : Continuous (pw d Y₁ Y₂) := by
  have c1 : Continuous Y₁ := continuous_iff_continuousAt.mpr fun x => (hm.hY₁ x).continuousAt
  have c2 : Continuous Y₂ := continuous_iff_continuousAt.mpr fun x => (hm.hY₂ x).continuousAt
  have := Continuous.if_le c1 c2 continuous_id continuous_const fun x hx => by
    have hx' : x = d := hx
    rw [hx', hm.junction]
  exact this

/-- `w = e^{-kx} (Y − 1)` decreases strictly on `[0, L]`: `w' = e^{-kx} (a − H)/s < 0`. -/
theorem w_anti :
    StrictAntiOn (fun x => exp (-(a / s) * x) * (pw d Y₁ Y₂ x - 1)) (Icc 0 L) := by
  have hs := h.s_pos
  set k := a / s with hk
  have h1 : ∀ x, HasDerivAt (fun x => exp (-k * x)) (exp (-k * x) * (-k)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-k)).exp
  have hA : StrictAntiOn (fun x => exp (-k * x) * (Y₁ x - 1)) (Icc 0 d) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-k * x) * (Y₁ x - 1))
        (exp (-k * x) * ((a - (1 + X x) / 2) / s)) x := fun x => by
      refine ((h1 x).mul ((hm.hY₁ x).sub_const 1)).congr_deriv ?_
      rw [hk]; field_simp; ring
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 d)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := h.X_nonneg hm hx.1.le
    have := h.a_lt
    exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos (by linarith) hs)
  have hB : StrictAntiOn (fun x => exp (-k * x) * (Y₂ x - 1)) (Icc d L) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-k * x) * (Y₂ x - 1))
        (exp (-k * x) * ((a - 1) / s)) x := fun x => by
      refine ((h1 x).mul ((hm.hY₂ x).sub_const 1)).congr_deriv ?_
      rw [hk]; field_simp; ring
    refine strictAntiOn_of_deriv_neg (convex_Icc d L)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [(hd x).deriv]
    have := h.a_lt
    exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos (by linarith) hs)
  have hA' : StrictAntiOn (fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) (Icc 0 d) :=
    fun x hx y hy hxy => by
      simp only [pw, if_pos hx.2, if_pos hy.2]; exact hA hx hy hxy
  have hB' : StrictAntiOn (fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) (Icc d L) :=
    fun x hx y hy hxy => by
      simp only [pw_of_ge' hm hx.1, pw_of_ge' hm hy.1]; exact hB hx hy hxy
  have := hA'.union hB' (isGreatest_Icc h.d_nonneg) (isLeast_Icc h.d_le)
  rwa [Icc_union_Icc_eq_Icc h.d_nonneg h.d_le] at this

/-- **The single sign change of `Y − 1`**. -/
theorem sign_change :
    ∃ x₀ ∈ Ioo 0 L, (∀ x ∈ Ico 0 x₀, 1 < pw d Y₁ Y₂ x) ∧ ∀ x ∈ Ioc x₀ L, pw d Y₁ Y₂ x < 1 := by
  set k := a / s with hk
  have hwc : Continuous fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1) := by
    have := cont_pw hm; fun_prop
  have hsine : ∫ x in (0 : ℝ)..L, (exp (-k * x) * (pw d Y₁ Y₂ x - 1)) *
      (exp (k * x) * sin (x - 0)) = 0 := by
    have e : ∫ x in (0 : ℝ)..L, (exp (-k * x) * (pw d Y₁ Y₂ x - 1)) *
        (exp (k * x) * sin (x - 0)) = ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sub_zero]
      have : exp (-k * x) * exp (k * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
      linear_combination (pw d Y₁ Y₂ x - 1) * sin x * this
    rw [e, hm.sine]
  have hec : Continuous fun x : ℝ => exp (k * x) := by fun_prop
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := ObtuseFive.centered_sign (e := fun x => exp (k * x))
    (m := fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) h.L_pos (by linarith [h.L_lt_pi])
    (fun x => exp_pos _) hec hwc (h.w_anti hm) hsine
  refine ⟨x₀, hx₀, fun x hx => ?_, fun x hx => ?_⟩
  · have := hpos x hx
    have := (mul_pos_iff_of_pos_left (exp_pos (-k * x))).mp this
    linarith
  · have := hneg x hx
    have : pw d Y₁ Y₂ x - 1 < 0 := by
      by_contra hn; push Not at hn
      have := mul_nonneg (exp_pos (-k * x)).le hn
      linarith
    linarith

/-- `v = Y(0) > 1`. -/
theorem one_lt_v : 1 < Y₁ 0 := by
  obtain ⟨x₀, hx₀, hpos, -⟩ := h.sign_change hm
  have := hpos 0 ⟨le_rfl, hx₀.1⟩
  simpa [pw, h.d_nonneg] using this

/-- `V = Y(L) < 1`. -/
theorem V_lt_one : pw d Y₁ Y₂ L < 1 := by
  obtain ⟨x₀, hx₀, -, hneg⟩ := h.sign_change hm
  exact hneg L ⟨hx₀.2, le_rfl⟩

/-- `Y ≥ V` on `[0, L]`. -/
theorem V_le {x : ℝ} (hx : x ∈ Icc 0 L) : pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x := by
  rcases eq_or_lt_of_le hx.2 with e | e
  · rw [e]
  have hw := h.w_anti hm hx ⟨h.L_pos.le, le_rfl⟩ e
  simp only at hw
  have hV := h.V_lt_one hm
  have hk : 0 ≤ a / s := h.k_nonneg
  have e1 : exp (-(a / s) * L) ≤ exp (-(a / s) * x) := exp_le_exp.mpr (by nlinarith [hx.1])
  have := exp_pos (-(a / s) * L)
  have h2 : exp (-(a / s) * L) * (pw d Y₁ Y₂ L - 1) ≥ exp (-(a / s) * x) * (pw d Y₁ Y₂ L - 1) :=
    mul_le_mul_of_nonpos_right e1 (by linarith)
  have h3 : exp (-(a / s) * x) * (pw d Y₁ Y₂ L - 1) < exp (-(a / s) * x) * (pw d Y₁ Y₂ x - 1) := by
    linarith
  have := (mul_lt_mul_iff_of_pos_left (exp_pos (-(a / s) * x))).mp h3
  linarith

/-- **The signs of Lemma 16.1.1**: `u > 0`, `v > 1 > V` and `Y(x) ≥ V` on `[0, L]`. -/
theorem signs :
    0 < u ∧ 1 < Y₁ 0 ∧ pw d Y₁ Y₂ L < 1 ∧ ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x :=
  ⟨h.u_pos hm, h.one_lt_v hm, h.V_lt_one hm, fun _ hx => h.V_le hm hx⟩

end Signs

end PrmW

/-- The standing hypotheses on `[π/2, θ₂]` with `0 < L ≤ θ₂` and `0 ≤ d ≤ min(L, H_max)`. -/
theorem prmW_of {θ L d : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂)
    (hd0 : 0 ≤ d) (hd : d ≤ min L (θ₂ / 2)) : PrmW (-cos θ) (sin θ) L d := by
  have hθ2 : θ₂ < 2 := FiveSofa.θ₂_lt_two
  have hπ : θ < π := by linarith [pi_gt_three]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  refine ⟨hs, by nlinarith [sin_sq_add_cos_sq θ],
    by linarith [cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos])],
    ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0 h1, hL0, by linarith, hd0, hd.trans (min_le_left _ _),
    ?_⟩
  rcases eq_or_lt_of_le hd0 with e | e
  · rw [← e]; norm_num
  · exact le_966_of e (hd.trans (min_le_right _ _))

/-- **Lemma 16.1.1 (The arms at prescribed lengths).** Let `π/2 ≤ θ ≤ θ₂`, `a = −cos θ`,
`s = sin θ`. For `0 < L ≤ θ₂` and `0 ≤ d ≤ min(L, H_max)`, `H_max = θ₂/2`:

* the coefficient matrix of the moment equations is nonsingular: `D_∗ > 0`, and
  `s D_∗ = Mden` is the pivot of the triangular system (`D_∗ ≤ 1`);
* the moment equations have the solution `u = uSol`, `v = vSol` (existence);
* they determine `u, v` uniquely: every solution has `u = uSol` and `v = vSol` (and final value
  `V = VSol`);
* every solution has `u > 0`, `v > 1 > V` and `Y(x) ≥ V` for `0 ≤ x ≤ L`. -/
theorem lemma_16_1_1 {θ L d : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂)
    (hd0 : 0 ≤ d) (hd : d ≤ min L (θ₂ / 2)) :
    (0 < Dstar (-cos θ) (sin θ) L d ∧ Dstar (-cos θ) (sin θ) L d ≤ 1 ∧
      Mden (-cos θ) (sin θ) L d = sin θ * Dstar (-cos θ) (sin θ) L d) ∧
    MomentSol (-cos θ) (sin θ) L d (uSol (-cos θ) (sin θ) L d) (Xs (-cos θ) (sin θ) L d)
      (Y1 (-cos θ) (sin θ) L d) (Y2 (-cos θ) (sin θ) L d) ∧
    ∀ u : ℝ, ∀ X Y₁ Y₂ : ℝ → ℝ, MomentSol (-cos θ) (sin θ) L d u X Y₁ Y₂ →
      (u = uSol (-cos θ) (sin θ) L d ∧ Y₁ 0 = vSol (-cos θ) (sin θ) L d ∧
        pw d Y₁ Y₂ L = VSol (-cos θ) (sin θ) L d) ∧
      0 < u ∧ 1 < Y₁ 0 ∧ pw d Y₁ Y₂ L < 1 ∧ ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x := by
  have h := prmW_of h0 h1 hL0 hL hd0 hd
  exact ⟨⟨h.Dstar_pos, h.Dstar_le_one, h.Mden_eq⟩, h.sol, fun u X Y₁ Y₂ hm =>
    ⟨h.unique hm, h.signs hm⟩⟩

end AngledSofa.Paper.L1611
