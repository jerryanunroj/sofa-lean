import SofaProof.Paper.Ch16L1622Sol

/-!
# Lemma 16.2.2, part 2: the cut derivatives and the bounds (16.14)

At fixed angle and length we differentiate the moment solution of `Ch16L1622Sol.lean` in the cut
`d`. This follows the proof of Lemma 16.2.2.

* `hasDerivAt_Rsp`: moving the cut changes the forcing by a point mass of weight `(1 - X(d))/(2s)`
  at `d`, and changes the first arm before the cut by `u_d e^{-kx}`.
* `hasDerivAt_uSol`, `hasDerivAt_vSol`, `hasDerivAt_VSol`: the derivatives `u_d`, `v_d`, `V_d`
  (`uD`, `vD`, `VD`).
* `point_mass`: the derivatives are the responses `∫ (P^k, W^k, K^k) dμ_d` to
  `2s dμ_d = (1 - X(d)) δ_d - u_d e^{-kx} 1_{x<d} dx`.
* `pd_formula`: `-p_d = (1 - X(d)) K^k(d) / (2 s D∗)`.
* `derivs_at_L`: at `d = L`, `u_d = v_d = 0` and `V_d = (1 - X(L))/(2s)`.
* `Prm.PK_le`: the joint bound (16.5), `P^k + r K^k ≤ 1`, using `sin L ≤ s` (`Prm.sinL_le`).
* `Prm.bounds_1614`: (16.14), `|V_d| + |u_d| ≤ J`, `|v_d| ≤ J`, `J ≤ s |1 - X(d)|`, where
  `J = ∫ |dμ_d|` (`Jtv`).
* `Prm.uD_mul_vD_nonneg`: `u_d` and `v_d` have the same weak sign.

The paper bounds `J ≤ s |1 - X(d)|` with `max K_L ≤ m_L`. Here we use `K^k(t) ≤ sin t ≤ t`,
`∫₀^d K^k e^{-kt} ≤ d²/2` and `s² > 1 - (7/20)²` (`num_1614`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1622

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621 AngledSofa.FiveSofa.Moments

/-! ## Differentiation in the cut -/

theorem hasDerivAt_int_left {f : ℝ → ℝ} (hf : Continuous f) (L d : ℝ) :
    HasDerivAt (fun d => ∫ x in d..L, f x) (-f d) d := by
  have h := (hf.integral_hasStrictDerivAt L d).hasDerivAt
  have e : (fun d => ∫ x in d..L, f x) = fun d => -∫ x in L..d, f x := by
    funext d; rw [integral_symm]
  rw [e]
  exact h.neg

/-- **Moving the cut in a response.** For a continuous kernel `q` and a differentiable initial value
`U`, `d/dd Rsp(q, d, U(d)) = q(d) (1 - X(d))/(2s) - (U'/(2s)) ∫₀^d q e^{-kx}`: a point mass of
weight `(1 - X(d))/(2s)` at the cut, plus the change `U' e^{-kx}` of the first arm before it. -/
theorem hasDerivAt_Rsp {a s L d U' : ℝ} (hs : s ≠ 0) {q U : ℝ → ℝ} (hq : Continuous q)
    (hU : HasDerivAt U U' d) :
    HasDerivAt (fun d => Rsp a s L q d (U d))
      (q d * (1 - Xu a s (U d) d) / (2 * s) - U' / (2 * s) * ∫ x in (0 : ℝ)..d, q x * ee a s x) d := by
  have hX := continuous_X0 (a := a) hs
  have hee := continuous_ee a s
  have h1 := hasDerivAt_int0 (f := fun x => q x * g₁ a s x) (by unfold g₁; fun_prop) d
  have h2 := hasDerivAt_int0 (f := fun x => q x * ee a s x) (by fun_prop) d
  have h3 := hasDerivAt_int_left (f := fun x => q x * (a / s - 1 / s)) (by fun_prop) L d
  have h4 := (h1.sub ((hU.div_const (2 * s)).mul h2)).add h3
  refine h4.congr_deriv ?_
  simp only [Xu, g₁]
  field_simp
  ring

/-! ### The derivatives of `u`, `v`, `V` -/

/-- `u_d = -K^k(d) (1 - X(d)) / (2 s · s D∗)`. -/
def uD (a s L d : ℝ) : ℝ :=
  -(Kk (a / s) L d * (1 - Xs a s L d d)) / (2 * s * Mden a s L d)

/-- `v_d = -(W^k(d) (1 - X(d)) - u_d ∫₀^d W^k e^{-kx}) / (2s)`. -/
def vD (a s L d : ℝ) : ℝ :=
  -(Wk (a / s) L d * (1 - Xs a s L d d) / (2 * s) -
    uD a s L d / (2 * s) * ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x)

/-- `V_d = (P^k(d) (1 - X(d)) - u_d ∫₀^d P^k e^{-kx}) / (2s)`. -/
def VD (a s L d : ℝ) : ℝ :=
  Pk (a / s) L d * (1 - Xs a s L d d) / (2 * s) -
    uD a s L d / (2 * s) * ∫ x in (0 : ℝ)..d, Pk (a / s) L x * ee a s x

theorem hasDerivAt_Mden {a s L : ℝ} (d : ℝ) :
    HasDerivAt (Mden a s L) (-(1 / (2 * s)) * (Kk (a / s) L d * ee a s d)) d := by
  have h := hasDerivAt_int0 (f := fun x => Kk (a / s) L x * ee a s x)
    ((contKk _ L).mul (continuous_ee a s)) d
  exact ((h.const_mul (1 / (2 * s))).const_sub s).congr_deriv (by ring)

theorem hasDerivAt_uSol {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (uSol a s L) (uD a s L d) d := by
  have hN := (hasDerivAt_Rsp (a := a) (s := s) (L := L) (U := fun _ => (0 : ℝ)) (U' := 0) hs
    (contKk (a / s) L) (hasDerivAt_const d 0)).neg
  have h := hN.div (hasDerivAt_Mden (a := a) (s := s) (L := L) d) hM
  refine h.congr_deriv ?_
  have e : uSol a s L d * Mden a s L d = -Rsp a s L (Kk (a / s) L) d 0 := by
    unfold uSol; field_simp
  simp only [uD, Xs, Xu] at e ⊢
  simp only [Xu, zero_mul, zero_add, zero_div, sub_zero, Pi.neg_apply] at h ⊢
  rw [← e]
  field_simp
  ring

theorem hasDerivAt_vSol {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (vSol a s L) (vD a s L d) d :=
  ((hasDerivAt_Rsp (L := L) hs (contWk (a / s) L) (hasDerivAt_uSol hs hM)).const_sub 1).congr_deriv
    (by simp only [vD, Xs])

theorem hasDerivAt_VSol {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (VSol a s L) (VD a s L d) d :=
  ((hasDerivAt_Rsp (L := L) hs (contPk (a / s) L) (hasDerivAt_uSol hs hM)).const_add 1).congr_deriv
    (by simp only [VD, Xs])

/-! ### The point-mass forcing -/

/-- The integral `∫ q dμ_d` against the variation of the forcing,
`2s dμ_d = (1 - X(d)) δ_d - u_d e^{-kx} 1_{x<d} dx` (proof of Lemma 16.2.2). -/
def muInt (a s L d : ℝ) (q : ℝ → ℝ) : ℝ :=
  ((1 - Xs a s L d d) * q d - uD a s L d * ∫ x in (0 : ℝ)..d, q x * ee a s x) / (2 * s)

/-- **The responses to the point-mass forcing** (proof of Lemma 16.2.2): the final value, the
initial value and the cosine moment respond as `V_d = ∫ P^k dμ_d`, `-v_d = ∫ W^k dμ_d` and
`-p_d = -s u_d = ∫ K^k dμ_d`. -/
theorem point_mass {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    VD a s L d = muInt a s L d (Pk (a / s) L) ∧ -vD a s L d = muInt a s L d (Wk (a / s) L) ∧
      -(s * uD a s L d) = muInt a s L d (Kk (a / s) L) := by
  refine ⟨by simp only [VD, muInt]; ring, by simp only [vD, muInt]; ring, ?_⟩
  simp only [uD, muInt, Mden] at hM ⊢
  generalize (∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x) = I at hM ⊢
  have hM' : 2 * s ^ 2 - I ≠ 0 := by
    intro h0; apply hM; field_simp; linarith
  have hM'' : s ^ 2 * 2 - I ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- **The cut derivative of the initial moment** (proof of Lemma 16.2.2):
`-p_d = (1 - X(d)) K^k(d) / (2 s D∗)`. -/
theorem pd_formula {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    -(s * uD a s L d) = (1 - Xs a s L d d) * Kk (a / s) L d / (2 * s * Dstar a s L d) := by
  have e : Mden a s L d = s * Dstar a s L d := by
    simp only [Mden, Dstar]; field_simp
  have hD : Dstar a s L d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e; exact hM e
  simp only [uD]
  rw [e]
  field_simp

/-- **At `d = L` the impulse changes only the final value** (proof of Lemma 16.2.2):
`u_d = v_d = 0` and `V_d = (1 - X(L))/(2s)`. -/
theorem derivs_at_L {a s L : ℝ} (hS : Sk (a / s) L ≠ 0) :
    uD a s L L = 0 ∧ vD a s L L = 0 ∧ VD a s L L = (1 - Xs a s L L L) / (2 * s) := by
  have hu : uD a s L L = 0 := by simp [uD, Kk_self _ hS]
  refine ⟨hu, ?_, ?_⟩
  · simp [vD, hu, Wk_self]
  · simp [VD, hu, Pk_self _ hS]

/-! ### The bounds (16.14) -/

/-- The total variation `J = ∫ |dμ_d| = (|1 - X(d)| + |u_d| ∫₀^d e^{-kx} dx)/(2s)`. -/
def Jtv (a s L d : ℝ) : ℝ :=
  (|1 - Xs a s L d d| + |uD a s L d| * ∫ x in (0 : ℝ)..d, ee a s x) / (2 * s)

theorem Kk_eq_sub (κ L t : ℝ) : Kk κ L t = sin t - sin L * Pk κ L t := by
  simp only [Kk, Pk]; ring

/-- The numerical step of `J ≤ s |1 - X(d)|`: `T ≤ (Q - 1)(Q - I)` for `Q = 2s² > 1.755`,
`T = d² ≤ 0.966²` and `I ≤ T/2`. -/
theorem num_1614 {Q T I : ℝ} (hQ : 1.755 < Q) (hT : T ≤ 0.933156)
    (hI : I ≤ T / 2) : T ≤ (Q - 1) * (Q - I) := by
  have h1 : (Q - 1) * (Q - T / 2) ≤ (Q - 1) * (Q - I) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : T * (Q + 1) ≤ 0.933156 * (Q + 1) := mul_le_mul_of_nonneg_right hT (by linarith)
  have h3 : 0.933156 * (Q + 1) ≤ 2 * Q * (Q - 1) := by nlinarith
  nlinarith

namespace Prm

variable {a s L : ℝ} (h : Prm a s L)
include h

/-- `sin L ≤ s` on the lengths `L ≤ H_max` ((16.1)). -/
theorem sinL_le : sin L ≤ s := by
  have hc := one_sub_sq_div_two_le_cos (x := L)
  have hL2 : L ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ h.L_pos.le h.L_le 2
  have hsq := sin_sq_add_cos_sq L
  have hs2 := h.s_sq_ge
  have hs := h.s_pos
  have hc0 : 0 ≤ 1 - L ^ 2 / 2 := by nlinarith
  have hcc : (1 - L ^ 2 / 2) ^ 2 ≤ cos L ^ 2 := pow_le_pow_left₀ hc0 hc 2
  nlinarith

theorem sinL_pos : 0 < sin L := sin_pos_of_pos_of_lt_pi h.L_pos h.L_lt_pi

theorem Pk_nonneg {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ Pk (a / s) L x := by
  have := Sk_nonneg (a / s) hx.1 (hx.2.trans h.L_lt_pi.le)
  have := h.Sk_pos'
  unfold Pk; positivity

theorem Sk_sub_nonneg {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ Sk (a / s) L - Sk (a / s) x := by
  have hi : ∀ a' b', IntervalIntegrable (fun t => exp (a / s * t) * sin t) MeasureTheory.volume a' b' :=
    fun a' b' => Continuous.intervalIntegrable (by fun_prop) _ _
  have e : Sk (a / s) L - Sk (a / s) x = ∫ t in x..L, exp (a / s * t) * sin t :=
    integral_interval_sub_left (hi 0 L) (hi 0 x)
  rw [e]
  exact integral_nonneg hx.2 fun t ht =>
    mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi (hx.1.trans ht.1)
      (ht.2.trans h.L_lt_pi.le))

theorem Wk_nonneg {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ Wk (a / s) L x := by
  have := h.Sk_sub_nonneg hx
  have := h.Sk_pos'
  unfold Wk; positivity

theorem Wk_le_one {x : ℝ} (hx : x ∈ Icc 0 L) : Wk (a / s) L x ≤ 1 := by
  have h1 := h.Sk_sub_nonneg hx
  have h2 := h.Sk_pos'
  have h3 := Sk_nonneg (a / s) hx.1 (hx.2.trans h.L_lt_pi.le)
  have h4 : exp (-(a / s) * x) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith [h.k_nonneg, hx.1]
  have h5 : (Sk (a / s) L - Sk (a / s) x) / Sk (a / s) L ≤ 1 := by
    rw [div_le_one h2]; linarith
  have h6 : 0 ≤ (Sk (a / s) L - Sk (a / s) x) / Sk (a / s) L := div_nonneg h1 h2.le
  simp only [Wk, neg_mul] at *
  rw [mul_div_assoc]
  nlinarith [exp_pos (-(a / s * x))]

/-- **The joint bound (16.5)**: `P^k + r K^k ≤ 1` on `[0, L]`. -/
theorem PK_le {x : ℝ} (hx : x ∈ Icc 0 L) : Pk (a / s) L x + Kk (a / s) L x / s ≤ 1 := by
  have hK := h.Kk_nonneg hx
  have hsL := h.sinL_pos
  have hle := h.sinL_le
  have hs := h.s_pos
  have h1 : Kk (a / s) L x / s ≤ Kk (a / s) L x / sin L :=
    div_le_div_of_nonneg_left hK hsL hle
  have h2 : Pk (a / s) L x + Kk (a / s) L x / sin L = sin x / sin L := by
    rw [Kk_eq_sub]; field_simp; ring
  have h3 : sin x ≤ sin L :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) h.L_le_half_pi hx.2
  have h4 : sin x / sin L ≤ 1 := by rw [div_le_one hsL]; exact h3
  linarith

theorem int_ee_le {d : ℝ} (hd : d ∈ Icc 0 L) : ∫ x in (0 : ℝ)..d, ee a s x ≤ d := by
  have := integral_mono_on (μ := MeasureTheory.volume) (f := ee a s) (g := fun _ => (1 : ℝ)) hd.1
    ((continuous_ee a s).intervalIntegrable _ _) intervalIntegrable_const
    fun x hx => h.ee_le_one hx.1
  simpa using this

theorem int_ee_nonneg {d : ℝ} (hd : d ∈ Icc 0 L) : 0 ≤ ∫ x in (0 : ℝ)..d, ee a s x :=
  integral_nonneg hd.1 fun x _ => (ee_pos a s x).le

/-- `∫₀^d q e^{-kx} ≤ ∫₀^d e^{-kx}` for a continuous kernel with `0 ≤ q ≤ 1` on `[0, d]`. -/
theorem int_q_ee_le {d : ℝ} (hd : d ∈ Icc 0 L) {q : ℝ → ℝ} (hq : Continuous q)
    (hq1 : ∀ x ∈ Icc 0 L, q x ≤ 1) :
    ∫ x in (0 : ℝ)..d, q x * ee a s x ≤ ∫ x in (0 : ℝ)..d, ee a s x :=
  integral_mono_on hd.1 ((hq.mul (continuous_ee a s)).intervalIntegrable _ _)
    ((continuous_ee a s).intervalIntegrable _ _) fun x hx => by
      have := hq1 x ⟨hx.1, hx.2.trans hd.2⟩
      have := ee_pos a s x
      nlinarith

theorem int_q_ee_nonneg {d : ℝ} (hd : d ∈ Icc 0 L) {q : ℝ → ℝ}
    (hq0 : ∀ x ∈ Icc 0 L, 0 ≤ q x) : 0 ≤ ∫ x in (0 : ℝ)..d, q x * ee a s x :=
  integral_nonneg hd.1 fun x hx =>
    mul_nonneg (hq0 x ⟨hx.1, hx.2.trans hd.2⟩) (ee_pos a s x).le

/-- **The bounds (16.14)**: `|V_d| + |u_d| ≤ J`, `|v_d| ≤ J` and `J ≤ s |1 - X(d)|`. -/
theorem bounds_1614 {d : ℝ} (hd : d ∈ Icc 0 L) :
    |VD a s L d| + |uD a s L d| ≤ Jtv a s L d ∧ |vD a s L d| ≤ Jtv a s L d ∧
      Jtv a s L d ≤ s * |1 - Xs a s L d d| := by
  have hs := h.s_pos
  have hM := h.Mden_pos hd
  have hMge := h.Mden_ge hd
  set σ := 1 - Xs a s L d d with hσ
  set K := Kk (a / s) L d with hKd
  set c := K / (2 * s * Mden a s L d) with hc
  have hK0 : 0 ≤ K := h.Kk_nonneg hd
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set E := ∫ x in (0 : ℝ)..d, ee a s x with hE
  set IP := ∫ x in (0 : ℝ)..d, Pk (a / s) L x * ee a s x with hIP
  set IK := ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x with hIK
  set IW := ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x with hIW
  have huD : uD a s L d = -(σ * c) := by
    simp only [uD, hc, hσ, hKd]; ring
  have hcK : c * (2 * s ^ 2 - IK) = K := by
    have : 2 * s * Mden a s L d = 2 * s ^ 2 - IK := by
      simp only [Mden, hIK]; field_simp
    rw [hc, ← this]; field_simp
  have hVD : VD a s L d = σ * ((Pk (a / s) L d + c * IP) / (2 * s)) := by
    simp only [VD, huD, hσ, hIP]; ring
  have hvD : vD a s L d = -(σ * ((Wk (a / s) L d + c * IW) / (2 * s))) := by
    simp only [vD, huD, hσ, hIW]; ring
  have hJ : Jtv a s L d = |σ| * ((1 + c * E) / (2 * s)) := by
    simp only [Jtv, huD, abs_neg, abs_mul, abs_of_nonneg hc0, hE, hσ]; ring
  have hP0 := h.Pk_nonneg hd
  have hW0 := h.Wk_nonneg hd
  have hW1 := h.Wk_le_one hd
  have hIP0 : 0 ≤ IP := h.int_q_ee_nonneg hd fun x hx => h.Pk_nonneg hx
  have hIW0 : 0 ≤ IW := h.int_q_ee_nonneg hd fun x hx => h.Wk_nonneg hx
  have hIK0 : 0 ≤ IK := h.int_Kee_nonneg hd
  have hIWE : IW ≤ E := h.int_q_ee_le hd (contWk _ L) fun x hx => h.Wk_le_one hx
  have hIPK : IP + IK / s ≤ E := by
    have e : IP + IK / s = ∫ x in (0 : ℝ)..d, (Pk (a / s) L x + Kk (a / s) L x / s) * ee a s x := by
      have c1 := contPk (a / s) L
      have c2 := contKk (a / s) L
      have c3 := continuous_ee a s
      rw [hIP, hIK, ← integral_div, ← integral_add
        ((by fun_prop : Continuous fun x => Pk (a / s) L x * ee a s x).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => Kk (a / s) L x * ee a s x / s).intervalIntegrable _ _)]
      congr 1; funext x; ring
    rw [e]
    exact h.int_q_ee_le hd (by have := contPk (a / s) L; have := contKk (a / s) L; fun_prop)
      fun x hx => h.PK_le hx
  have hPK := h.PK_le hd
  have hσa := abs_nonneg σ
  refine ⟨?_, ?_, ?_⟩
  · rw [hVD, huD, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc0, hJ,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Pk (a / s) L d + c * IP) / (2 * s))]
    have key : (Pk (a / s) L d + c * IP) / (2 * s) + c ≤ (1 + c * E) / (2 * s) := by
      have e2 : 2 * s * c = (K + c * IK) / s := by
        field_simp; linear_combination hcK
      rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      have : c * (IP + IK / s) ≤ c * E := mul_le_mul_of_nonneg_left hIPK hc0
      have e3 : Pk (a / s) L d + c * IP + c * (2 * s) =
          (Pk (a / s) L d + K / s) + c * (IP + IK / s) := by
        rw [mul_comm c (2 * s), e2]; field_simp; ring
      rw [e3]
      linarith
    nlinarith
  · rw [hvD, abs_neg, abs_mul, hJ,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Wk (a / s) L d + c * IW) / (2 * s))]
    apply mul_le_mul_of_nonneg_left _ hσa
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := mul_le_mul_of_nonneg_left hIWE hc0
    linarith
  · rw [hJ, mul_comm s]
    apply mul_le_mul_of_nonneg_left _ hσa
    rw [div_le_iff₀ (by positivity)]
    -- `c E ≤ d²/(2s² - d²/2) ≤ 2s² - 1`
    have hE := h.int_ee_le hd
    have hE0 := h.int_ee_nonneg hd
    have hKd' : K ≤ d := (Kk_le_sin (a / s) h.L_pos h.L_lt_pi.le hd.1 hd.2).trans (sin_le hd.1)
    have hs2 := h.s_sq_ge
    have hd2 : d ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ hd.1 (hd.2.trans h.L_le) 2
    have hIKd := h.int_Kee_le hd
    have hden : 0 < 2 * s ^ 2 - IK := by
      have : d ^ 2 / 2 < 2 * s ^ 2 := by norm_num at hd2; nlinarith
      linarith
    have hcE : c * E * (2 * s ^ 2 - IK) ≤ d ^ 2 := by
      have : c * E * (2 * s ^ 2 - IK) = K * E := by rw [mul_right_comm, hcK]
      rw [this, sq]
      exact mul_le_mul hKd' hE hE0 hd.1
    have hnum : d ^ 2 ≤ (2 * s ^ 2 - 1) * (2 * s ^ 2 - IK) :=
      num_1614 (by nlinarith) (by norm_num at hd2 ⊢; linarith) hIKd
    have : c * E ≤ 2 * s ^ 2 - 1 := by
      clear_value σ K c E IP IK IW
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_right hcon hden
      linarith
    linarith [this, show s * (2 * s) = 2 * s ^ 2 by ring]

/-- **The two cut derivatives have the same weak sign** (proof of Lemma 16.2.2). -/
theorem uD_mul_vD_nonneg {d : ℝ} (hd : d ∈ Icc 0 L) : 0 ≤ uD a s L d * vD a s L d := by
  have hs := h.s_pos
  have hM := h.Mden_pos hd
  have hK0 := h.Kk_nonneg hd
  have hW0 := h.Wk_nonneg hd
  have hIW0 : 0 ≤ ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x :=
    h.int_q_ee_nonneg hd fun x hx => h.Wk_nonneg hx
  set c := Kk (a / s) L d / (2 * s * Mden a s L d) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have huD : uD a s L d = -((1 - Xs a s L d d) * c) := by
    simp only [uD, hc]; ring
  have hvD : vD a s L d = -((1 - Xs a s L d d) *
      ((Wk (a / s) L d + c * ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x) / (2 * s))) := by
    simp only [vD, huD]; ring
  rw [huD, hvD]
  have : 0 ≤ (Wk (a / s) L d + c * ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x) / (2 * s) := by
    positivity
  have := mul_nonneg hc0 this
  nlinarith [sq_nonneg (1 - Xs a s L d d)]

end Prm

end AngledSofa.Paper.L1622
