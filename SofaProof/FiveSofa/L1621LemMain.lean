import SofaProof.FiveSofa.L1621LemLen
import SofaProof.FiveSofa.L1621LemInt
import SofaProof.FiveSofa.L1621BridgeY
import SofaProof.FiveSofa.L1621Cheb

/-!
# Lemma 16.2.1 (16.12), the initial response and the chord bound (16.22)

At an interface root, along the fixed-length direction `v` of `GainDir`:

* `lem1621 : Lem1621`: `ṗ < 0`, `v̇ < 0`, `V̇ > 0` (Lemma 16.2.1, (16.12));
* `sineMomentV : SineMomentV`: `-s v̇ > (1 - a)/4` (proof of Lemma 16.3.1, "Both ends of the
  reflected arm");
* `chord1622 : Chord1622`: `s² V̇ ≥ m_L (w - a + (v - w)/4)` ((16.22)).

The total variation `y = yTot` of the reflected arm solves `y' = κ y + f∗/s²` with `κ = a/s`
(`hasDerivAt_yTot`). Its forcing is `f∗ = R - e^{-κx} ṗ/2` with
`R = Y - a/2 - aX + r² j/2` (proof of Lemma 16.2.1, in `θ`-units). By (16.13) (`cheb1613`) and
`u + a < 1/2`, `R ≥ Y - a > 0` (`R_alg`). The abstract response theory of `L1621LemResp.lean`
then gives the three results.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.ObtuseFive AngledSofa.FivePhase AngledSofa.PivotNum AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- **The equation for the total variation of the reflected arm** (proof of Lemma 16.2.1):
`y' = -k y + (R - e^{kx} ṗ/2)/s²` with Lean's `k = cot θ`,
`R = Y + cos θ/2 + cos θ X + j/(2s)` and `ṗ = cos θ u + s u̇`. -/
theorem hasDerivAt_yTot {θ : ℝ} (hθ : θ ∈ AngW) (u w du dv x : ℝ) :
    HasDerivAt (yTot θ u w du dv)
      (-(cos θ / sin θ) * yTot θ u w du dv x +
        ((Yf θ u w x + cos θ / 2 + cos θ * Xf θ u x + jI θ u x / (2 * sin θ)) -
          exp (cos θ / sin θ * x) * (cos θ * u + sin θ * du) / 2) / sin θ ^ 2) x := by
  have hs := (sin_pos_W hθ).ne'
  have h1 := hasDerivAt_dYθ_x hθ u w x
  have h2 := hasDerivAt_Yf_x hs 1 0 x
  have h3 := hasDerivAt_Yf_x hs 0 0 x
  have h4 := hasDerivAt_Yf_x hs 0 1 x
  have h := (h1.add ((h2.sub h3).const_mul du)).add ((h4.sub h3).const_mul dv)
  have hf : yTot θ u w du dv = fun x =>
      dYθ θ u w x + du * (Yf θ 1 0 x - Yf θ 0 0 x) + dv * (Yf θ 0 1 x - Yf θ 0 0 x) := rfl
  rw [hf]
  refine h.congr_deriv ?_
  have hX1 := Xf_affine hs 1 x
  have hform := dXθ_formula hθ u x
  have hdX : dXθ θ u x =
      (-(jI θ u x / sin θ) - cos θ * (Xf θ u x - exp (cos θ / sin θ * x) * u)) / sin θ := by
    rw [eq_div_iff hs]; linear_combination hform
  rw [hX1, hdX]
  field_simp
  ring

/-- **The bound `R ≥ Y - a`** (proof of Lemma 16.2.1): from (16.13),
`a X - j/2 ≤ a X - (X - u)²/4 ≤ a(u + a) ≤ a/2`. -/
theorem R_alg {a u X J : ℝ} (ha0 : 0 ≤ a) (hu0 : 0 ≤ u) (hX : u ≤ X) (hua : u + a < 1 / 2)
    (hJ : (X ^ 2 - u ^ 2) / 2 ≤ J) : 0 ≤ a / 2 - a * X + J / 2 := by
  have h1 : 0 ≤ a * (1 / 2 - u - a) := mul_nonneg ha0 (by linarith)
  have h2 := sq_nonneg (X - u - 2 * a)
  have h3 : 0 ≤ u * (X - u) := mul_nonneg hu0 (by linarith)
  nlinarith

/-- The numerical step of `sineMomentV`: `(1 - κL/2)(L - m_L) > 1/4`. -/
theorem sine_numeric {κ L m : ℝ} (hκ : κ < 0.377) (hL : 2 / 3 < L)
    (hL1 : L ≤ 0.966) (hm : m < 1 / 3) : 1 / 4 < (1 - κ * L / 2) * (L - m) := by
  have h1 : κ * L ≤ 0.377 * 0.966 := mul_le_mul hκ.le hL1 (by linarith) (by norm_num)
  have h2 : 0.8 < 1 - κ * L / 2 := by norm_num at h1 ⊢; linarith
  have h3 : 1 / 3 < L - m := by linarith
  have := mul_lt_mul h2 h3.le (by norm_num) (by linarith)
  norm_num at this ⊢; linarith

/-- **The abstract gain at a root**: the conclusions of Lemma 16.2.1, of the initial response
bound and of (16.22), from the static data of the arm `Y` and the forcing bound `R ≥ Y - a`. -/
theorem gain_abstract {s a κ L w dv dp : ℝ} {Y R y : ℝ → ℝ} (hs : 0 < s) (hsg : 0.93 ≤ s)
    (hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 7 / 20) (hκa : κ * s = a) (hL0 : 0 < L)
    (hL1 : L ≤ 0.966) (hLlen : 2 / 3 < L) (hYc : Continuous Y)
    (hVle : ∀ x ∈ Icc 0 L, Y L ≤ Y x) (hVgt : 2 / 3 < Y L) (hY0 : Y 0 = w)
    (hchord : ∀ x ∈ Icc 0 L, Y L + (w - Y L) * (1 - x / L) ≤ Y x)
    (hsec : ∀ q : ℝ → ℝ, Continuous q → RatioSin q L → 0 ≤ ∫ x in (0 : ℝ)..L, q x * (Y x - 1))
    (hRc : Continuous R) (hRY : ∀ x ∈ Icc 0 L, Y x - a ≤ R x)
    (hy : ∀ x, HasDerivAt y (κ * y x + (R x - exp (-κ * x) * dp / 2) / s ^ 2) x)
    (hI : ∫ x in (0 : ℝ)..L, y x * sin x = 0) (hRm : ∫ x in (0 : ℝ)..L, y x * cos x = dp)
    (hy0' : y 0 = dv) :
    dp < 0 ∧ dv < 0 ∧ 0 < y L ∧ (1 - a) / 4 < -(s * dv) ∧
      mL L * (Y L - a + (w - Y L) / 4) ≤ s ^ 2 * y L := by
  have hpi := pi_gt_three
  have hLπ2 : L < π / 2 := by linarith
  have hLπ : L < π := by linarith
  have hκ0 : 0 ≤ κ := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hs; linarith
  have hκ1 : κ < 0.377 := by
    by_contra h; push Not at h
    have := mul_le_mul h hsg (by norm_num) hκ0
    norm_num at this; linarith
  have hRpos : ∀ x ∈ Icc 0 L, 0 < R x := fun x hx => by
    have := hRY x hx; have := hVle x hx; linarith
  have hD : 1 - cos L < 2 * s ^ 2 := by
    have := one_sub_sq_div_two_le_cos (x := L)
    nlinarith
  obtain ⟨hdp0, hy0, hyL⟩ := lem1621_core hκ0 hs hL0 hLπ hD hRc hy hRpos hI hRm
  rw [hy0'] at hy0
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  set F : ℝ → ℝ := fun x => (R x - exp (-κ * x) * dp / 2) / s ^ 2 with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hS := Sk_pos κ hL0 hLπ.le
  have hs2 : 0 < s ^ 2 := by positivity
  have hFge : ∀ x ∈ Icc 0 L, (Y x - a) / s ^ 2 ≤ F x := fun x hx => by
    simp only [hF]
    apply div_le_div_of_nonneg_right _ hs2.le
    have := mul_neg_of_pos_of_neg (exp_pos (-κ * x)) hdp0
    linarith [hRY x hx]
  refine ⟨hdp0, hy0, hyL, ?_, ?_⟩
  · -- the initial response
    have hinit := initial_response hS.ne' hyc hFc hy hI
    rw [hy0'] at hinit
    set G : ℝ → ℝ := fun x => exp (-κ * x) * WL L x with hG
    have hGc : Continuous G := by have := continuous_WL L; simp only [hG]; fun_prop
    have hG0 : ∀ x ∈ Icc 0 L, 0 ≤ G x := fun x hx =>
      mul_nonneg (exp_pos _).le (WL_nonneg hL0 hLπ.le hx)
    have h1 : ∫ x in (0 : ℝ)..L, G x * ((Y x - a) / s ^ 2) ≤
        ∫ x in (0 : ℝ)..L, Wk κ L x * F x := by
      have hWc : Continuous (Wk κ L) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wk κ L x).continuousAt
      refine intervalIntegral.integral_mono_on hL0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
      have hYa : 0 ≤ (Y x - a) / s ^ 2 := by
        apply div_nonneg _ hs2.le; linarith [hVle x hx]
      have hWG := Wk_ge hκ0 hL0 hLπ.le hx.1 hx.2
      exact mul_le_mul hWG (hFge x hx) hYa ((hG0 x hx).trans hWG)
    have hrG : RatioSin G L :=
      (ratio_of_anti hLπ2.le (antitoneOn_expWL hκ0 hL0 hLπ.le) hG0).2
    have h2 := hsec G hGc hrG
    have h3 := integral_expWL_ge hκ0 hL0 hLπ.le
    have e : ∫ x in (0 : ℝ)..L, G x * ((Y x - a) / s ^ 2) =
        ((∫ x in (0 : ℝ)..L, G x * (Y x - 1)) + (1 - a) * ∫ x in (0 : ℝ)..L, G x) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_div]
      congr 1; funext x; ring
    rw [e, hinit] at h1
    have hnum := sine_numeric hκ1 hLlen hL1 (mL_lt hL0 hL1)
    have h1a : 0 < 1 - a := by linarith
    have k1 : (1 - a) * ((1 - κ * L / 2) * (L - mL L)) ≤ -dv * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 h1a.le
      have h1' := (div_le_iff₀ hs2).mp h1
      linarith
    have k2 : (1 - a) / 4 < (1 - a) * ((1 - κ * L / 2) * (L - mL L)) := by
      have := mul_lt_mul_of_pos_left hnum h1a; linarith
    have k3 : -dv * s ^ 2 ≤ -dv * s := by
      have h0 : 0 < -dv := by linarith
      have : s ^ 2 ≤ s := by nlinarith
      exact mul_le_mul_of_nonneg_left this h0.le
    linarith
  · -- the chord bound
    have hfin := final_response hS.ne' hyc hFc hy hI
    have hB0 : 0 ≤ w - Y L := by have := hVle 0 ⟨le_rfl, hL0.le⟩; rw [hY0] at this; linarith
    have h1 : ∫ x in (0 : ℝ)..L, (1 - WL L x) * (Y L - a + (w - Y L) * (1 - x / L)) / s ^ 2 ≤
        ∫ x in (0 : ℝ)..L, Pk κ L x * F x := by
      have hPc : Continuous (Pk κ L) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Pk κ L x).continuousAt
      have hWc := continuous_WL L
      refine intervalIntegral.integral_mono_on hL0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
      have hch := hchord x hx
      have hW1 : 0 ≤ 1 - WL L x := by linarith [WL_le_one hL0 hLπ.le x]
      have hPW := Pk_ge hκ0 hL0 hLπ hx.1 hx.2
      have hGF : (Y L - a + (w - Y L) * (1 - x / L)) / s ^ 2 ≤ F x :=
        le_trans (div_le_div_of_nonneg_right (by linarith) hs2.le) (hFge x hx)
      have hG0 : 0 ≤ (Y L - a + (w - Y L) * (1 - x / L)) / s ^ 2 := by
        apply div_nonneg _ hs2.le
        have : 0 ≤ 1 - x / L := by rw [sub_nonneg, div_le_one hL0]; exact hx.2
        have := mul_nonneg hB0 this
        linarith
      rw [mul_div_assoc]
      exact mul_le_mul hPW hGF hG0 (hW1.trans hPW)
    rw [intervalIntegral.integral_div, hfin] at h1
    have h2 := chord_integral (A := Y L - a) hL0 hLπ.le hB0
    have := (div_le_iff₀ hs2).mp h1
    linarith

/-- **The fixed-length variation at an interface root**: Lemma 16.2.1 (16.12), the initial
response bound and the chord bound (16.22). -/
theorem gain_core {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir θ₀ c₀ v) :
    fderiv ℝ pP (θ₀, c₀) v < 0 ∧ fderiv ℝ vP (θ₀, c₀) v < 0 ∧ 0 < fderiv ℝ VP (θ₀, c₀) v ∧
      (1 + cos θ₀) / 4 < -(sin θ₀ * fderiv ℝ vP (θ₀, c₀) v) ∧
      Moments.mL (θ₀ - c₀.2.1 - c₀.1) *
          (VP (θ₀, c₀) + cos θ₀ + (vP (θ₀, c₀) - VP (θ₀, c₀)) / 4) ≤
        sin θ₀ ^ 2 * fderiv ℝ VP (θ₀, c₀) v := by
  have hV := bridge_VP' hd
  have hI := bridge_momI' hd
  have hRm := bridge_momR' hd
  obtain ⟨hθ, hr, he, hv1, -, -, -⟩ := hd
  have hW := Ico_sub_W hθ
  have hpP := bridge_pP (p0 := (θ₀, c₀)) hW hv1
  obtain ⟨φ, ψ, lam⟩ := c₀
  simp only at he hr hpP hV hI hRm ⊢
  obtain ⟨hs, hsa, ha0, ha1, -, -⟩ := trig_facts hθ
  have hsne := hs.ne'
  have hVeq := VP_eq (p := (θ₀, (φ, ψ, lam))) hsne
  have hLlen := two_thirds_lt_L hθ hr he
  have hM := (momentSetup_obtuse hθ hr).1
  have hLP : LP (θ₀, (φ, ψ, lam)) = θ₀ - ψ - φ := rfl
  rw [hLP] at hV hI hRm hVeq
  have huM : (fI θ₀ lam φ - tan (θ₀ / 2)) / sin θ₀ = uP (θ₀, (φ, ψ, lam)) := rfl
  rw [huM] at hM
  have hX : ∀ x, Xa θ₀ φ lam x = Xf θ₀ (uP (θ₀, (φ, ψ, lam))) x := fun x => Xa_eq_Xf hsne φ lam x
  have hY : ∀ x, Y₁a θ₀ φ lam x = Yf θ₀ (uP (θ₀, (φ, ψ, lam))) (vP (θ₀, (φ, ψ, lam))) x :=
    fun x => Y₁a_eq_Yf hsne φ lam x
  generalize uP (θ₀, (φ, ψ, lam)) = u at hM hX hY hV hI hRm hVeq hpP ⊢
  generalize vP (θ₀, (φ, ψ, lam)) = w at hY hV hI hRm hVeq ⊢
  generalize fderiv ℝ uP (θ₀, (φ, ψ, lam)) v = du at hV hI hRm hpP ⊢
  generalize fderiv ℝ vP (θ₀, (φ, ψ, lam)) v = dv at hV hI hRm ⊢
  generalize fderiv ℝ pP (θ₀, (φ, ψ, lam)) v = dp at hRm hpP ⊢
  generalize fderiv ℝ VP (θ₀, (φ, ψ, lam)) v = dV at hV ⊢
  rw [hVeq]
  have hL0 : 0 < θ₀ - ψ - φ := hM.L_pos
  have hu0 : 0 < u := hM.u_pos
  have hXu : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), u ≤ Xf θ₀ u x := fun x hx => by
    rw [← hX]; exact SetupO.X_ge_u hM hx
  have hVle : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w (θ₀ - ψ - φ) ≤ Yf θ₀ u w x := fun x hx => by
    have := hM.V_le hx
    rwa [SetupO.pw_eq le_rfl, SetupO.pw_eq hx.2, hY, hY] at this
  have hVgt : 2 / 3 < Yf θ₀ u w (θ₀ - ψ - φ) := by
    have := hM.V_gt
    rwa [SetupO.pw_eq le_rfl, hY] at this
  have hY0 : Yf θ₀ u w 0 = w := Yf_zero hsne u w
  have hchord : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w (θ₀ - ψ - φ) +
      (w - Yf θ₀ u w (θ₀ - ψ - φ)) * (1 - x / (θ₀ - ψ - φ)) ≤ Yf θ₀ u w x := fun x hx => by
    have := SetupO.chord_le hM hx
    rwa [hY, hY, hY, hY0] at this
  have hsec : ∀ q : ℝ → ℝ, Continuous q → RatioSin q (θ₀ - ψ - φ) →
      0 ≤ ∫ x in (0 : ℝ)..θ₀ - ψ - φ, q x * (Yf θ₀ u w x - 1) := fun q hq hrq => by
    have := hM.second_comparison hq hrq
    rwa [intervalIntegral.integral_congr (g := fun x => q x * (Yf θ₀ u w x - 1)) fun x hx => by
      rw [uIcc_of_le hL0.le] at hx
      simp only [SetupO.pw_eq hx.2, hY]] at this
  have hua := SetupO.u_add_a_lt hM
  have hcheb : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), (Xf θ₀ u x ^ 2 - u ^ 2) / 2 ≤ jI θ₀ u x / sin θ₀ :=
    fun x hx => cheb1613 θ₀ hθ u x hu0.le (by linarith [hM.u_lt]) hx.1
      (by linarith [hx.2, hM.L_le])
  have hjc : Continuous (jI θ₀ u) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_jI u x).continuousAt
  have hRY : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w x - -cos θ₀ ≤
      Yf θ₀ u w x + cos θ₀ / 2 + cos θ₀ * Xf θ₀ u x + jI θ₀ u x / (2 * sin θ₀) := fun x hx => by
    have := R_alg ha0 hu0.le (hXu x hx) hua (hcheb x hx)
    have e : jI θ₀ u x / (2 * sin θ₀) = jI θ₀ u x / sin θ₀ / 2 := by field_simp
    rw [e]; linarith
  have hy : ∀ x, HasDerivAt (yTot θ₀ u w du dv)
      (-(cos θ₀ / sin θ₀) * yTot θ₀ u w du dv x +
        ((Yf θ₀ u w x + cos θ₀ / 2 + cos θ₀ * Xf θ₀ u x + jI θ₀ u x / (2 * sin θ₀)) -
          exp (-(-(cos θ₀ / sin θ₀)) * x) * dp / 2) / sin θ₀ ^ 2) x := by
    intro x
    refine (hasDerivAt_yTot hW u w du dv x).congr_deriv ?_
    rw [neg_neg, hpP]
  have hy0 : yTot θ₀ u w du dv 0 = dv := by
    simp only [yTot, dYθ_zero hW, Yf_zero hsne]; ring
  have hκa : -(cos θ₀ / sin θ₀) * sin θ₀ = -cos θ₀ := by field_simp
  have hYc := continuous_Yf θ₀ u w
  have hXc := continuous_Xf θ₀ u
  obtain ⟨k1, k2, k3, k4, k5⟩ := gain_abstract hs hM.s_ge hM.s_le ha0 ha1 hκa hL0 hM.L_le hLlen
    hYc hVle hVgt hY0 hchord hsec (by fun_prop) hRY hy hI hRm hy0
  rw [← hV] at k3 k5
  refine ⟨k1, k2, k3, by linarith, ?_⟩
  have e : Yf θ₀ u w (θ₀ - ψ - φ) + cos θ₀ + (w - Yf θ₀ u w (θ₀ - ψ - φ)) / 4 =
      Yf θ₀ u w (θ₀ - ψ - φ) - -cos θ₀ + (w - Yf θ₀ u w (θ₀ - ψ - φ)) / 4 := by ring
  rw [e]; exact k5

theorem lem1621 : Lem1621 := fun _ _ _ hd =>
  ⟨(gain_core hd).1, (gain_core hd).2.1, (gain_core hd).2.2.1⟩

theorem sineMomentV : SineMomentV := fun _ _ _ hd => (gain_core hd).2.2.2.1

theorem chord1622 : Chord1622 := fun _ _ _ hd => (gain_core hd).2.2.2.2

end AngledSofa.FiveSofa.L1621
