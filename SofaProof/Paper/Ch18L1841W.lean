import SofaProof.Paper.Ch18L1841

/-!
# Lemma 18.4.1: the `W^{1,2}` extension

Completes Lemma 18.4.1 (`Ch18L1841.lean`).

* `ekContinuousW12`: the support expression `E_ϰ` is continuous in `W^{1,2}` on Lipschitz
  data (`EKContinuousW12`). The proof uses Cauchy–Schwarz for the integrals of products and
  the one-dimensional Sobolev bound `f(t)² ≤ (2 + 1/ϰ)‖f‖²_{W^{1,2}}` for the point values.
* `exists_C2_w12`: `C²` data are `W^{1,2}`-dense among Lipschitz data, with the end values kept.
* `lemma1841_extension`: `Q_ϰ(K)` is the limit of `Q_ϰ(d_n) = J(Γ_{d_n})` along every
  sequence of `C²` data `d_n ∈ H¹_ϰ` converging to `d_K` in `W^{1,2}`, and such sequences exist.
-/

noncomputable section

namespace AngledSofa.Paper.L184

open Real Set MeasureTheory intervalIntegral Filter Topology
open AngledSofa.Obtuse AngledSofa.Obtuse.Concavity

section L2

variable {L : ℝ}

/-- The squared `L²` norm `∫_0^L f²`. -/
def nsq (L : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..L, f t ^ 2

lemma nsq_nonneg (hL : 0 ≤ L) (f : ℝ → ℝ) : 0 ≤ nsq L f :=
  intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz on `[0, L]` for bounded measurable functions. -/
lemma abs_integral_mul_le (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : BM L f) (hg : BM L g) :
    |∫ t in (0 : ℝ)..L, f t * g t| ≤ sqrt (nsq L f) * sqrt (nsq L g) := by
  set B := ∫ t in (0 : ℝ)..L, f t * g t
  have key : ∀ x : ℝ, 0 ≤ nsq L g * (x * x) + (-2 * B) * x + nsq L f := by
    intro x
    have e : (fun t => (x * g t - f t) ^ 2) =
        fun t => (x * x) * g t ^ 2 - (2 * x) * (f t * g t) + f t ^ 2 := by funext t; ring
    have h : ∫ t in (0 : ℝ)..L, (x * g t - f t) ^ 2 =
        nsq L g * (x * x) + (-2 * B) * x + nsq L f := by
      rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · unfold nsq; ring
      · exact ((hg.pow 2).const_mul _).ii hL
      · exact ((hf.mul hg).const_mul _).ii hL
      · exact (((hg.pow 2).const_mul _).sub ((hf.mul hg).const_mul _)).ii hL
      · exact (hf.pow 2).ii hL
    rw [← h]; exact intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _
  have hd := discrim_le_zero key
  rw [discrim] at hd
  rw [← sqrt_mul (nsq_nonneg hL f)]
  apply abs_le_sqrt
  nlinarith

/-- A pointwise quadratic bound integrates to a bound on `nsq`. -/
lemma nsq_le (hL : 0 ≤ L) {f g h : ℝ → ℝ} (hf : BM L f) (hg : BM L g) (hh : BM L h)
    {c1 c2 : ℝ} (hle : ∀ t ∈ Icc 0 L, f t ^ 2 ≤ c1 * g t ^ 2 + c2 * h t ^ 2) :
    nsq L f ≤ c1 * nsq L g + c2 * nsq L h := by
  unfold nsq
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (((hg.pow 2).const_mul _).ii hL)
      (((hh.pow 2).const_mul _).ii hL)]
  exact intervalIntegral.integral_mono_on hL ((hf.pow 2).ii hL)
    ((((hg.pow 2).const_mul _).add ((hh.pow 2).const_mul _)).ii hL) hle

/-- `L²` convergence of a sequence of functions on `[0, L]`. -/
def L2T (L : ℝ) (u : ℕ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  Tendsto (fun n => nsq L fun t => u n t - U t) atTop (𝓝 0)

lemma bound_of_continuous {c : ℝ → ℝ} (hc : Continuous c) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 L, |c t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht => by
    have := hM t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩

/-- `L²` convergence is preserved by `c₁ u + c₂ v + c₃` with continuous coefficients. -/
lemma L2T.lin (hL : 0 ≤ L) {u v : ℕ → ℝ → ℝ} {U V : ℝ → ℝ} (hu : ∀ n, BM L (u n))
    (hU : BM L U) (hv : ∀ n, BM L (v n)) (hV : BM L V) (h1 : L2T L u U) (h2 : L2T L v V)
    {c1 c2 c3 : ℝ → ℝ} (hc1 : Continuous c1) (hc2 : Continuous c2) (hc3 : Continuous c3) :
    L2T L (fun n t => c1 t * u n t + c2 t * v n t + c3 t)
      (fun t => c1 t * U t + c2 t * V t + c3 t) := by
  obtain ⟨M1, hM1, hb1⟩ := bound_of_continuous (L := L) hc1
  obtain ⟨M2, hM2, hb2⟩ := bound_of_continuous (L := L) hc2
  have b1 : BM L c1 := BM.of_continuous hc1
  have b2 : BM L c2 := BM.of_continuous hc2
  have b3 : BM L c3 := BM.of_continuous hc3
  refine squeeze_zero (fun n => nsq_nonneg hL _) (fun n => nsq_le (c1 := 2 * M1 ^ 2)
    (c2 := 2 * M2 ^ 2) hL ((((b1.mul (hu n)).add (b2.mul (hv n))).add b3).sub
      (((b1.mul hU).add (b2.mul hV)).add b3)) ((hu n).sub hU) ((hv n).sub hV) fun t ht => ?_) ?_
  · have e1 := hb1 t ht
    have e2 := hb2 t ht
    have s1 : c1 t ^ 2 ≤ M1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
    have s2 : c2 t ^ 2 ≤ M2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
    have hx := sq_nonneg (u n t - U t)
    have hy := sq_nonneg (v n t - V t)
    have q : (c1 t * u n t + c2 t * v n t + c3 t - (c1 t * U t + c2 t * V t + c3 t)) ^ 2 ≤
        2 * (c1 t ^ 2 * (u n t - U t) ^ 2) + 2 * (c2 t ^ 2 * (v n t - V t) ^ 2) := by
      nlinarith [sq_nonneg (c1 t * (u n t - U t) - c2 t * (v n t - V t))]
    nlinarith [mul_le_mul_of_nonneg_right s1 hx, mul_le_mul_of_nonneg_right s2 hy]
  · simpa using (h1.const_mul (2 * M1 ^ 2)).add (h2.const_mul (2 * M2 ^ 2))

lemma L2T.add (hL : 0 ≤ L) {u v : ℕ → ℝ → ℝ} {U V : ℝ → ℝ} (hu : ∀ n, BM L (u n))
    (hU : BM L U) (hv : ∀ n, BM L (v n)) (hV : BM L V) (h1 : L2T L u U) (h2 : L2T L v V) :
    L2T L (fun n t => u n t + v n t) (fun t => U t + V t) := by
  have := L2T.lin hL hu hU hv hV h1 h2 (c1 := fun _ => 1) (c2 := fun _ => 1) (c3 := fun _ => 0)
    continuous_const continuous_const continuous_const
  simpa using this

lemma L2T.congr (hL : 0 ≤ L) {u u' : ℕ → ℝ → ℝ} {U : ℝ → ℝ}
    (h : ∀ n, ∀ᵐ t, t ∈ Ioo 0 L → u n t = u' n t) (hu : L2T L u U) : L2T L u' U := by
  refine Tendsto.congr (fun n => ?_) hu
  unfold nsq
  refine integral_congr_ioo hL ?_
  filter_upwards [h n] with t ht ht'
  rw [ht ht']

/-- Products converge under `L²` convergence of both factors. -/
lemma L2T.integral_mul (hL : 0 ≤ L) {u v : ℕ → ℝ → ℝ} {U V : ℝ → ℝ} (hu : ∀ n, BM L (u n))
    (hU : BM L U) (hv : ∀ n, BM L (v n)) (hV : BM L V) (h1 : L2T L u U) (h2 : L2T L v V) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..L, u n t * v n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..L, U t * V t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set a := fun n => nsq L fun t => u n t - U t
  set b := fun n => nsq L fun t => v n t - V t
  have hbd : ∀ n, ‖(∫ t in (0 : ℝ)..L, u n t * v n t) - ∫ t in (0 : ℝ)..L, U t * V t‖ ≤
      sqrt (a n) * sqrt (2 * b n + 2 * nsq L V) + sqrt (nsq L U) * sqrt (b n) := by
    intro n
    have e : (∫ t in (0 : ℝ)..L, u n t * v n t) - ∫ t in (0 : ℝ)..L, U t * V t =
        (∫ t in (0 : ℝ)..L, (u n t - U t) * v n t) + ∫ t in (0 : ℝ)..L, U t * (v n t - V t) := by
      rw [← intervalIntegral.integral_sub (((hu n).mul (hv n)).ii hL) ((hU.mul hV).ii hL),
        ← intervalIntegral.integral_add ((((hu n).sub hU).mul (hv n)).ii hL)
          ((hU.mul ((hv n).sub hV)).ii hL)]
      congr 1; funext t; ring
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_integral_mul_le hL ((hu n).sub hU) (hv n)).trans ?_
      refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (sqrt_nonneg _)
      exact nsq_le hL (hv n) ((hv n).sub hV) hV fun t _ => by
        nlinarith [sq_nonneg (v n t - 2 * V t)]
    · exact abs_integral_mul_le hL hU ((hv n).sub hV)
  refine squeeze_zero (fun n => norm_nonneg _) hbd ?_
  have ha : Tendsto (fun n => sqrt (a n)) atTop (𝓝 0) := by simpa using h1.sqrt
  have hb : Tendsto (fun n => sqrt (b n)) atTop (𝓝 0) := by simpa using h2.sqrt
  have hc : Tendsto (fun n => sqrt (2 * b n + 2 * nsq L V)) atTop
      (𝓝 (sqrt (2 * 0 + 2 * nsq L V))) := ((h2.const_mul 2).add_const _).sqrt
  simpa using (ha.mul hc).add (hb.const_mul (sqrt (nsq L U)))

end L2

section Point

variable {L : ℝ}

lemma lipI_mono' {f : ℝ → ℝ} (hf : LipI L f) {x : ℝ} (hx : x ≤ L) : LipI x f := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, hK.mono (Icc_subset_Icc le_rfl hx)⟩

lemma deriv_sub_ae (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : LipI L f) (hg : LipI L g) :
    ∀ᵐ t, t ∈ Ioo 0 L → deriv (fun t => f t - g t) t = deriv f t - deriv g t := by
  filter_upwards [hf.ae_diff hL, hg.ae_diff hL] with t h1 h2 ht
  exact deriv_sub (h1 ht) (h2 ht)

/-- The one-dimensional Sobolev bound: `f(t)² ≤ (2 + 1/L) (∫ f² + ∫ f'²)` on `[0, L]`. -/
lemma sq_le_nsq (hL : 0 < L) {f : ℝ → ℝ} (hf : LipI L f) {t : ℝ} (ht : t ∈ Icc 0 L) :
    f t ^ 2 ≤ (2 + 1 / L) * (nsq L f + nsq L (deriv f)) := by
  set N := nsq L f + nsq L (deriv f) with hN
  have bf := BM.of_lip hf
  have bd := BM.deriv hf
  have hN' : ∫ s in (0 : ℝ)..L, (f s ^ 2 + deriv f s ^ 2) = N := by
    rw [intervalIntegral.integral_add ((bf.pow 2).ii hL.le) ((bd.pow 2).ii hL.le)]; rfl
  have step1 : ∀ x ∈ Icc 0 L, |f x ^ 2 - f 0 ^ 2| ≤ N := by
    intro x hx
    have lx := lipI_mono' hf hx.2
    have hd : ∀ᵐ s, s ∈ Ioo 0 x → HasDerivAt (fun s => f s * f s) (2 * (f s * deriv f s)) s := by
      filter_upwards [hf.ae_diff hL.le] with s hs hs'
      have h := (hs ⟨hs'.1, hs'.2.trans_le hx.2⟩).hasDerivAt
      exact (h.mul h).congr_deriv (by ring)
    have e := ftc hx.1 (lx.mul lx) hd
    have bx : BM x fun s => 2 * (f s * deriv f s) :=
      ((BM.of_lip lx).mul (BM.deriv lx)).const_mul 2
    have hi : IntervalIntegrable (fun s => f s ^ 2 + deriv f s ^ 2) volume 0 L :=
      ((bf.pow 2).add (bd.pow 2)).ii hL.le
    have hix : IntervalIntegrable (fun s => f s ^ 2 + deriv f s ^ 2) volume 0 x :=
      (((BM.of_lip lx).pow 2).add ((BM.deriv lx).pow 2)).ii hx.1
    rw [show f x ^ 2 - f 0 ^ 2 = f x * f x - f 0 * f 0 by ring, ← e]
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    refine (intervalIntegral.integral_mono_on hx.1 (bx.ii hx.1).abs hix fun s _ => ?_).trans ?_
    · rw [abs_mul, abs_mul, abs_two]
      nlinarith [sq_nonneg (|f s| - |deriv f s|), sq_abs (f s), sq_abs (deriv f s)]
    · rw [← hN']
      exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun s => by positivity) hi
  have hfn : 0 ≤ nsq L (deriv f) := nsq_nonneg hL.le _
  have step2 : L * f 0 ^ 2 ≤ nsq L f + L * N := by
    have h := intervalIntegral.integral_mono_on hL.le (f := fun _ => f 0 ^ 2)
      (g := fun s => f s ^ 2 + N) intervalIntegrable_const
      (((bf.pow 2).add (BM.const L N)).ii hL.le) fun s hs => by
        have := step1 s hs; rw [abs_le] at this; linarith
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add ((bf.pow 2).ii hL.le)
      intervalIntegrable_const, intervalIntegral.integral_const] at h
    simpa [nsq] using h
  have h0 : f 0 ^ 2 ≤ nsq L f / L + N := by
    rw [div_add' _ _ _ hL.ne', le_div_iff₀ hL]; linarith
  have h1 := step1 t ht
  rw [abs_le] at h1
  have hfN : nsq L f / L ≤ N / L := div_le_div_of_nonneg_right (by linarith) hL.le
  have : (2 + 1 / L) * N = 2 * N + N / L := by field_simp
  linarith

/-- Convergence in `W^{1,2}` gives convergence of point values. -/
lemma tendsto_apply_of_w12 (hL : 0 < L) {u : ℕ → ℝ → ℝ} {U : ℝ → ℝ} (hu : ∀ n, LipI L (u n))
    (hU : LipI L U) (h0 : L2T L u U) (h1 : L2T L (fun n => deriv (u n)) (deriv U)) {t : ℝ}
    (ht : t ∈ Icc 0 L) : Tendsto (fun n => u n t) atTop (𝓝 (U t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n, ‖u n t - U t‖ ≤ sqrt ((2 + 1 / L) * (nsq L (fun s => u n s - U s) +
      nsq L fun s => deriv (u n) s - deriv U s)) := by
    intro n
    have hd : nsq L (deriv fun s => u n s - U s) = nsq L fun s => deriv (u n) s - deriv U s := by
      unfold nsq
      refine integral_congr_ioo hL.le ?_
      filter_upwards [deriv_sub_ae hL.le (hu n) hU] with s hs hs'
      rw [hs hs']
    rw [Real.norm_eq_abs, ← hd]
    exact abs_le_sqrt (sq_le_nsq hL ((hu n).sub hU) ht)
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  simpa using ((Tendsto.add h0 h1).const_mul (2 + 1 / L)).sqrt

end Point

section Cont

variable {θ κ : ℝ}

/-- `E_ϰ` as a function of the eight basic quantities
`(∫ a², ∫ ȧ², ∫ b², ∫ ḃ², ∫ q₁ q̇₂, a(0), a(ϰ), b(ϰ))`. -/
def EKpsi (θ κ : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  (1 / 2) * (x 0 - x 1) + (1 / 2) * (x 2 - x 3) +
    (1 / 2) * (x 6 * ((x 6 + cos (θ + κ) / 2) / sin (θ + κ) * cos (θ + κ) +
      1 / 2 * sin (θ + κ)) + (x 6 + cos (θ + κ) / 2) / sin (θ + κ) / 2) +
    (1 / 2) * (x 7 * ((cos θ * x 7 - cos κ * x 5) / sin (κ - θ) * cos κ +
        (sin θ * x 7 - sin κ * x 5) / sin (κ - θ) * sin κ) -
      x 5 * ((cos θ * x 7 - cos κ * x 5) / sin (κ - θ) * cos θ +
        (sin θ * x 7 - sin κ * x 5) / sin (κ - θ) * sin θ)) +
    x 4 +
    1 / 2 * ((x 6 * cos κ - x 7 * cos (θ + κ)) / sin θ -
        (1 + cos θ)⁻¹ * (sin (θ + κ) + sin κ) + (x 6 - 1 - cos (θ + κ) / 2) / sin (θ + κ)) *
      (-(1 / 2) - ((x 6 * sin κ - x 7 * sin (θ + κ)) / sin θ -
        (1 + cos θ)⁻¹ * (-cos (θ + κ) - cos κ)))

lemma continuous_EKpsi : Continuous (EKpsi θ κ) := by
  unfold EKpsi; fun_prop

lemma integral_sq_sub (hκ : 0 ≤ κ) {f g : ℝ → ℝ} (hf : BM κ f) (hg : BM κ g) :
    ∫ t in (0 : ℝ)..κ, (f t ^ 2 - g t ^ 2) =
      (∫ t in (0 : ℝ)..κ, f t * f t) - ∫ t in (0 : ℝ)..κ, g t * g t := by
  rw [← intervalIntegral.integral_sub ((hf.mul hf).ii hκ) ((hg.mul hg).ii hκ)]
  congr 1; funext t; ring

lemma EK_eq (hκ : 0 ≤ κ) {a b : ℝ → ℝ} (ha : LipI κ a) (hb : LipI κ b) :
    EK θ κ a b = EKpsi θ κ ![∫ t in (0 : ℝ)..κ, a t * a t,
      ∫ t in (0 : ℝ)..κ, deriv a t * deriv a t, ∫ t in (0 : ℝ)..κ, b t * b t,
      ∫ t in (0 : ℝ)..κ, deriv b t * deriv b t,
      ∫ t in (0 : ℝ)..κ, qd1 θ a b t * deriv (qd2 θ a b) t, a 0, a κ, b κ] := by
  rw [EK, integral_sq_sub hκ (BM.of_lip ha) (BM.deriv ha),
    integral_sq_sub hκ (BM.of_lip hb) (BM.deriv hb)]
  simp only [EKpsi, PpK, PmK, tV0, tV1, qd1, qd2, yL1, yL2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

/-- The corner coordinate `q₁` as a combination with continuous coefficients. -/
lemma qd1_eq (a b : ℝ → ℝ) (t : ℝ) : qd1 θ a b t =
    cos t / sin θ * a t + -cos (θ + t) / sin θ * b t +
      -((1 + cos θ)⁻¹ * (sin (θ + t) + sin t)) := by
  simp only [qd1, yL1]; ring

/-- `q̇₂` a.e. for Lipschitz data. -/
lemma deriv_qd2_ae (hκ : 0 ≤ κ) {a b : ℝ → ℝ} (ha : LipI κ a) (hb : LipI κ b) :
    ∀ᵐ t, t ∈ Ioo 0 κ → deriv (qd2 θ a b) t =
      (sin t / sin θ * deriv a t + -sin (θ + t) / sin θ * deriv b t + 0) +
        (cos t / sin θ * a t + -cos (θ + t) / sin θ * b t +
          -((1 + cos θ)⁻¹ * (sin (θ + t) + sin t))) := by
  filter_upwards [ha.ae_diff hκ, hb.ae_diff hκ] with t h1 h2 ht
  have hA := (h1 ht).hasDerivAt
  have hB := (h2 ht).hasDerivAt
  have h : HasDerivAt (qd2 θ a b) _ t :=
    (((hA.mul (hasDerivAt_sin t)).sub (hB.mul (((hasDerivAt_id' t).const_add θ).sin))).div_const
      (sin θ)).sub
      (((((hasDerivAt_id' t).const_add θ).cos.neg).sub (hasDerivAt_cos t)).const_mul
        (1 + cos θ)⁻¹)
  rw [h.deriv]; ring

/-- **Lemma 18.4.1, the continuity**: for `0 < ϰ`, `E_ϰ` is continuous in `W^{1,2}` on
Lipschitz data. -/
theorem ekContinuousW12 (hκ : 0 < κ) : EKContinuousW12 θ κ := by
  intro a b A B ha hb hA hB hw
  have hκ' := hκ.le
  -- the four `L²` convergences
  have split : ∀ n, w12dist κ (A n) (B n) a b = nsq κ (fun t => A n t - a t) +
      nsq κ (fun t => deriv (A n) t - deriv a t) + nsq κ (fun t => B n t - b t) +
      nsq κ (fun t => deriv (B n) t - deriv b t) := by
    intro n
    have i1 := (((BM.of_lip (hA n)).sub (BM.of_lip ha)).pow 2).ii hκ'
    have i2 := (((BM.deriv (hA n)).sub (BM.deriv ha)).pow 2).ii hκ'
    have i3 := (((BM.of_lip (hB n)).sub (BM.of_lip hb)).pow 2).ii hκ'
    have i4 := (((BM.deriv (hB n)).sub (BM.deriv hb)).pow 2).ii hκ'
    unfold w12dist nsq
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  have nn := fun f => nsq_nonneg hκ' f
  have hA0 : L2T κ A a := squeeze_zero (fun n => nn _) (fun n => by
    rw [← sub_nonneg] at *; linarith [split n, nn (fun t => deriv (A n) t - deriv a t),
      nn (fun t => B n t - b t), nn (fun t => deriv (B n) t - deriv b t)]) hw
  have hA1 : L2T κ (fun n => deriv (A n)) (deriv a) := squeeze_zero (fun n => nn _) (fun n => by
    linarith [split n, nn (fun t => A n t - a t),
      nn (fun t => B n t - b t), nn (fun t => deriv (B n) t - deriv b t)]) hw
  have hB0 : L2T κ B b := squeeze_zero (fun n => nn _) (fun n => by
    linarith [split n, nn (fun t => deriv (A n) t - deriv a t),
      nn (fun t => A n t - a t), nn (fun t => deriv (B n) t - deriv b t)]) hw
  have hB1 : L2T κ (fun n => deriv (B n)) (deriv b) := squeeze_zero (fun n => nn _) (fun n => by
    linarith [split n, nn (fun t => deriv (A n) t - deriv a t),
      nn (fun t => B n t - b t), nn (fun t => A n t - a t)]) hw
  -- bounded measurability
  have bA := fun n => BM.of_lip (hA n)
  have bA' := fun n => BM.deriv (hA n)
  have bB := fun n => BM.of_lip (hB n)
  have bB' := fun n => BM.deriv (hB n)
  have ba := BM.of_lip ha
  have ba' := BM.deriv ha
  have bb := BM.of_lip hb
  have bb' := BM.deriv hb
  have cc : ∀ f : ℝ → ℝ, Continuous f → BM κ f := fun f hf => BM.of_continuous hf
  -- the corner terms
  set c1 : ℝ → ℝ := fun t => cos t / sin θ
  set c2 : ℝ → ℝ := fun t => -cos (θ + t) / sin θ
  set c3 : ℝ → ℝ := fun t => -((1 + cos θ)⁻¹ * (sin (θ + t) + sin t))
  set d1 : ℝ → ℝ := fun t => sin t / sin θ
  set d2 : ℝ → ℝ := fun t => -sin (θ + t) / sin θ
  have k1 : Continuous c1 := by fun_prop
  have k2 : Continuous c2 := by fun_prop
  have k3 : Continuous c3 := by fun_prop
  have m1 : Continuous d1 := by fun_prop
  have m2 : Continuous d2 := by fun_prop
  have k0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have lP := L2T.lin hκ' bA ba bB bb hA0 hB0 k1 k2 k3
  have lQ1 := L2T.lin hκ' bA' ba' bB' bb' hA1 hB1 m1 m2 k0
  have lQ := L2T.add hκ' (fun n => ((((cc _ m1).mul (bA' n)).add ((cc _ m2).mul (bB' n))).add
      (BM.const κ 0))) ((((cc _ m1).mul ba').add ((cc _ m2).mul bb')).add (BM.const κ 0))
    (fun n => ((((cc _ k1).mul (bA n)).add ((cc _ k2).mul (bB n))).add (cc _ k3)))
    ((((cc _ k1).mul ba).add ((cc _ k2).mul bb)).add (cc _ k3)) lQ1 lP
  have hPQ := L2T.integral_mul hκ'
    (fun n => ((((cc _ k1).mul (bA n)).add ((cc _ k2).mul (bB n))).add (cc _ k3)))
    ((((cc _ k1).mul ba).add ((cc _ k2).mul bb)).add (cc _ k3))
    (fun n => (((((cc _ m1).mul (bA' n)).add ((cc _ m2).mul (bB' n))).add
      (BM.const κ 0)).add ((((cc _ k1).mul (bA n)).add ((cc _ k2).mul (bB n))).add (cc _ k3))))
    (((((cc _ m1).mul ba').add ((cc _ m2).mul bb')).add (BM.const κ 0)).add
      ((((cc _ k1).mul ba).add ((cc _ k2).mul bb)).add (cc _ k3))) lP lQ
  have eI : ∀ {u v : ℝ → ℝ}, LipI κ u → LipI κ v →
      ∫ t in (0 : ℝ)..κ, qd1 θ u v t * deriv (qd2 θ u v) t =
        ∫ t in (0 : ℝ)..κ, (c1 t * u t + c2 t * v t + c3 t) *
          ((d1 t * deriv u t + d2 t * deriv v t + 0) + (c1 t * u t + c2 t * v t + c3 t)) := by
    intro u v hu hv
    refine integral_congr_ioo hκ' ?_
    filter_upwards [deriv_qd2_ae (θ := θ) hκ' hu hv] with t ht ht'
    rw [ht ht', qd1_eq]
  have e4 : Tendsto (fun n => ∫ t in (0 : ℝ)..κ, qd1 θ (A n) (B n) t *
      deriv (qd2 θ (A n) (B n)) t) atTop
      (𝓝 (∫ t in (0 : ℝ)..κ, qd1 θ a b t * deriv (qd2 θ a b) t)) := by
    rw [eI ha hb]
    exact hPQ.congr fun n => (eI (hA n) (hB n)).symm
  have e0 := L2T.integral_mul hκ' bA ba bA ba hA0 hA0
  have e1 := L2T.integral_mul hκ' bA' ba' bA' ba' hA1 hA1
  have e2 := L2T.integral_mul hκ' bB bb bB bb hB0 hB0
  have e3 := L2T.integral_mul hκ' bB' bb' bB' bb' hB1 hB1
  have e5 := tendsto_apply_of_w12 hκ hA ha hA0 hA1 (t := 0) ⟨le_rfl, hκ'⟩
  have e6 := tendsto_apply_of_w12 hκ hA ha hA0 hA1 (t := κ) ⟨hκ', le_rfl⟩
  have e7 := tendsto_apply_of_w12 hκ hB hb hB0 hB1 (t := κ) ⟨hκ', le_rfl⟩
  rw [show (fun n => EK θ κ (A n) (B n)) = fun n => EKpsi θ κ ![_, _, _, _, _, _, _, _] from
    funext fun n => EK_eq hκ' (hA n) (hB n), EK_eq hκ' ha hb]
  refine (continuous_EKpsi.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · simpa using e0
  · simpa using e1
  · simpa using e2
  · simpa using e3
  · simpa using e4
  · simpa using e5
  · simpa using e6
  · simpa using e7

end Cont

section Density

open scoped ContDiff

variable {κ : ℝ}

/-- Smooth functions are dense in `L²(0, ϰ)` among bounded measurable functions. -/
lemma exists_smooth_L2 (hκ : 0 < κ) {h : ℝ → ℝ} (hh : BM κ h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ nsq κ (fun t => h t - g t) ≤ δ ^ 2 := by
  set μ := volume.restrict (Ioo (0 : ℝ) κ)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := hh.2
  have hm : MemLp h 2 μ := MemLp.of_bound hh.1 M
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hM x hx))
  obtain ⟨g, -, hg, hle⟩ := hm.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) hδ
  have cg : Continuous g := hg.continuous
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := κ)).exists_bound_of_continuousOn
    cg.continuousOn
  have hgm : MemLp g 2 μ := MemLp.of_bound cg.aestronglyMeasurable Mg
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => hMg x (Ioo_subset_Icc_self hx)))
  have hmg := hm.sub hgm
  rw [hmg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hδ.le] at hle
  have e2 : ((2 : ENNReal).toReal) = 2 := by norm_num
  rw [e2, ← one_div, ← Real.sqrt_eq_rpow, sqrt_le_iff] at hle
  refine ⟨g, hg, le_trans (le_of_eq ?_) hle.2⟩
  unfold nsq
  rw [intervalIntegral.integral_of_le hκ.le, integral_Ioc_eq_integral_Ioo]
  congr 1; funext x
  simp [sq_abs]

/-- Approximation of one Lipschitz datum by a `C²` function with the same end values. -/
lemma exists_C2_approx (hκ : 0 < κ) {f : ℝ → ℝ} (hf : LipI κ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ F 0 = f 0 ∧ F κ = f κ ∧
      nsq κ (fun t => F t - f t) ≤ 4 * κ ^ 2 * δ ^ 2 ∧
      nsq κ (fun t => deriv F t - deriv f t) ≤ 4 * δ ^ 2 := by
  obtain ⟨g, hg, hgδ⟩ := exists_smooth_L2 hκ (BM.deriv hf) hδ
  have cg : Continuous g := hg.continuous
  set G : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, g x with hGdef
  have hG : ∀ t, HasDerivAt G (g t) t := fun t => (cg.integral_hasStrictDerivAt 0 t).hasDerivAt
  set lam := (f κ - f 0 - G κ) / κ with hlam
  set F : ℝ → ℝ := fun t => f 0 + G t + lam * t with hFdef
  have hF : ∀ t, HasDerivAt F (g t + lam) t := fun t =>
    (((hG t).const_add (f 0)).add ((hasDerivAt_id t).const_mul lam)).congr_deriv (by simp)
  have dF : deriv F = fun t => g t + lam := funext fun t => (hF t).deriv
  have cF : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hF t).differentiableAt, by simp, ?_⟩
    rw [dF]
    exact (hg.of_le (by exact_mod_cast le_top)).add contDiff_const
  have bfd := BM.deriv hf
  have bg : BM κ g := BM.of_continuous cg
  -- `λ ϰ = ∫ (f' − g)`
  have hftc : f κ - f 0 = ∫ t in (0 : ℝ)..κ, deriv f t := by
    refine (ftc hκ.le hf ?_).symm
    filter_upwards [hf.ae_diff hκ.le] with t ht ht'
    exact (ht ht').hasDerivAt
  have hlk : lam * κ = ∫ t in (0 : ℝ)..κ, (deriv f t - g t) := by
    rw [hlam, div_mul_cancel₀ _ hκ.ne', intervalIntegral.integral_sub (bfd.ii hκ.le)
      (bg.ii hκ.le), ← hftc]
  have hl2 : lam ^ 2 * κ ≤ δ ^ 2 := by
    have h := abs_integral_mul_le hκ.le (bfd.sub bg) (BM.const κ 1)
    simp only [mul_one] at h
    have h1 : nsq κ (fun _ => (1 : ℝ)) = κ := by simp [nsq]
    rw [h1, ← hlk] at h
    have h2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
    rw [mul_pow, mul_pow, sq_sqrt (nsq_nonneg hκ.le _), sq_sqrt hκ.le] at h2
    have h3 : lam ^ 2 * κ * κ ≤ δ ^ 2 * κ := by nlinarith
    exact le_of_mul_le_mul_right h3 hκ
  have hd : nsq κ (fun t => deriv F t - deriv f t) ≤ 4 * δ ^ 2 := by
    rw [dF]
    have h := nsq_le (c1 := 2) (c2 := 2) hκ.le ((bg.add (BM.const κ lam)).sub bfd) (bfd.sub bg)
      (BM.const κ lam) fun t _ => by
        nlinarith [sq_nonneg (deriv f t - g t + lam)]
    have h1 : nsq κ (fun _ => lam) = κ * lam ^ 2 := by simp [nsq]
    rw [h1] at h
    nlinarith
  refine ⟨F, cF, by simp [hFdef, hGdef], ?_, ?_, hd⟩
  · simp only [hFdef]; rw [hlam]; field_simp; ring
  · -- `(F − f)(t) = ∫_0^t (F' − f')`, then Cauchy–Schwarz on `[0, t]`
    have lF : LipI κ F := LipI.of_contDiff (cF.of_le (by norm_num))
    have hpt : ∀ t ∈ Icc 0 κ, (F t - f t) ^ 2 ≤ 4 * δ ^ 2 * κ := by
      intro t ht
      have lt := lipI_mono' (lF.sub hf) ht.2
      have lFt := lipI_mono' lF ht.2
      have lft := lipI_mono' hf ht.2
      have e := ftc ht.1 lt (g := fun s => deriv F s - deriv f s) (by
        filter_upwards [hf.ae_diff hκ.le] with s hs hs'
        exact ((hF s).congr_deriv (by rw [dF])).sub (hs ⟨hs'.1, hs'.2.trans_le ht.2⟩).hasDerivAt)
      have h0 : F 0 - f 0 = 0 := by simp [hFdef, hGdef]
      rw [h0, sub_zero] at e
      have h := abs_integral_mul_le ht.1 ((BM.deriv lFt).sub (BM.deriv lft)) (BM.const t 1)
      simp only [mul_one] at h
      rw [e] at h
      have h1 : nsq t (fun _ => (1 : ℝ)) = t := by simp [nsq]
      rw [h1] at h
      have hmono : nsq t (fun s => deriv F s - deriv f s) ≤
          nsq κ (fun s => deriv F s - deriv f s) :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun s => sq_nonneg _) ((((BM.deriv lF).sub bfd).pow 2).ii hκ.le)
      have h2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
      rw [mul_pow, sq_sqrt (nsq_nonneg ht.1 _), sq_sqrt ht.1] at h2
      calc (F t - f t) ^ 2 ≤ nsq t (fun s => deriv F s - deriv f s) * t := h2
        _ ≤ nsq κ (fun s => deriv F s - deriv f s) * t := mul_le_mul_of_nonneg_right hmono ht.1
        _ ≤ 4 * δ ^ 2 * t := mul_le_mul_of_nonneg_right hd ht.1
        _ ≤ 4 * δ ^ 2 * κ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h := intervalIntegral.integral_mono_on hκ.le
      ((((BM.of_lip lF).sub (BM.of_lip hf)).pow 2).ii hκ.le)
      (intervalIntegrable_const (c := 4 * δ ^ 2 * κ)) hpt
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul] at h
    unfold nsq; nlinarith

lemma w12dist_split (hκ : 0 ≤ κ) {A B a b : ℝ → ℝ} (hA : LipI κ A) (hB : LipI κ B)
    (ha : LipI κ a) (hb : LipI κ b) :
    w12dist κ A B a b = nsq κ (fun t => A t - a t) + nsq κ (fun t => deriv A t - deriv a t) +
      nsq κ (fun t => B t - b t) + nsq κ (fun t => deriv B t - deriv b t) := by
  have i1 := (((BM.of_lip hA).sub (BM.of_lip ha)).pow 2).ii hκ
  have i2 := (((BM.deriv hA).sub (BM.deriv ha)).pow 2).ii hκ
  have i3 := (((BM.of_lip hB).sub (BM.of_lip hb)).pow 2).ii hκ
  have i4 := (((BM.deriv hB).sub (BM.deriv hb)).pow 2).ii hκ
  unfold w12dist nsq
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]

/-- **Density of `C²` data** (Lemma 18.4.1): every Lipschitz datum `(a, b)` on `[0, ϰ]` is the
`W^{1,2}` limit of `C²` data with the same values at `0` and `ϰ`; in particular data in
`H¹_ϰ` are limits of `C²` data in `H¹_ϰ`. -/
theorem exists_C2_w12 (hκ : 0 < κ) {a b : ℝ → ℝ} (ha : LipI κ a) (hb : LipI κ b) :
    ∃ A B : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 2 (A n) ∧ ContDiff ℝ 2 (B n) ∧ A n 0 = a 0 ∧
      A n κ = a κ ∧ B n 0 = b 0 ∧ B n κ = b κ) ∧
      Tendsto (fun n => w12dist κ (A n) (B n) a b) atTop (𝓝 0) := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose A hA using fun n => exists_C2_approx hκ ha (hδ n)
  choose B hB using fun n => exists_C2_approx hκ hb (hδ n)
  refine ⟨A, B, fun n => ⟨(hA n).1, (hB n).1, (hA n).2.1, (hA n).2.2.1, (hB n).2.1,
    (hB n).2.2.1⟩, ?_⟩
  have lA : ∀ n, LipI κ (A n) := fun n => LipI.of_contDiff ((hA n).1.of_le (by norm_num))
  have lB : ∀ n, LipI κ (B n) := fun n => LipI.of_contDiff ((hB n).1.of_le (by norm_num))
  have hlim : Tendsto (fun n : ℕ => (8 * κ ^ 2 + 8) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (8 * κ ^ 2 + 8)
    rwa [zero_pow two_ne_zero, mul_zero] at this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · rw [w12dist_split hκ.le (lA n) (lB n) ha hb]
    have := nsq_nonneg hκ.le
    linarith [this (fun t => A n t - a t), this (fun t => deriv (A n) t - deriv a t),
      this (fun t => B n t - b t), this (fun t => deriv (B n) t - deriv b t)]
  · rw [w12dist_split hκ.le (lA n) (lB n) ha hb]
    linarith [(hA n).2.2.2.1, (hA n).2.2.2.2, (hB n).2.2.2.1, (hB n).2.2.2.2]

end Density

/-! ## Lemma 18.4.1 with the extension -/

/-- **Lemma 18.4.1** (the area in support coordinates). Let `π/2 < θ < π`, `0 < ε < γ`,
`ϰ = γ − ε`, and let `K` be a normalized `ϰ`-cap (`a_K(ϰ) = ½ cos ε`) with data `d_K`.
Then `Q_ϰ(K)` is the value at `d_K` of the continuous `W^{1,2}` extension of `Q_ϰ(d) = J(Γ_d)`
from `C²` data in `H¹_ϰ`:
* (density) `d_K ∈ H¹_ϰ` is a `W^{1,2}` limit of `C²` data in `H¹_ϰ`;
* (extension) for every sequence of `C²` data `d_n ∈ H¹_ϰ` with `d_n → d_K` in `W^{1,2}`,
  `Q_ϰ(d_n) → Q_ϰ(K)`.
The `C²` data are taken on `ℝ`; only their values on `[0, ϰ]` enter. -/
theorem lemma1841_extension {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε)
    (hε1 : ε < π - θ) {K : Set ℝ²} (hK : IsCapK θ (π - θ - ε) K)
    (hnorm : dataA K θ (π - θ - ε) = 1 / 2 * cos ε) :
    (∃ A B : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 2 (A n) ∧ ContDiff ℝ 2 (B n) ∧
        A n (π - θ - ε) = 1 / 2 * cos ε ∧ B n 0 = 1 / 2) ∧
      Tendsto (fun n => w12dist (π - θ - ε) (A n) (B n) (dataA K θ) (dataB K)) atTop (𝓝 0)) ∧
    ∀ A B : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 2 (A n) ∧ ContDiff ℝ 2 (B n) ∧
        A n (π - θ - ε) = 1 / 2 * cos ε ∧ B n 0 = 1 / 2) →
      Tendsto (fun n => w12dist (π - θ - ε) (A n) (B n) (dataA K θ) (dataB K)) atTop (𝓝 0) →
      Tendsto (fun n => QdK θ ε (A n) (B n)) atTop (𝓝 (QK K θ (π - θ - ε))) := by
  have hκ0 : 0 < π - θ - ε := by linarith
  obtain ⟨hC, hCap⟩ := lemma1841 h0 h1 hε0 hε1
  obtain ⟨la, lb, hQ⟩ := hCap K hK
  have hb0 : dataB K 0 = 1 / 2 := dataB_zero_of_fullHeight hK.subset hK.fullHeight
  refine ⟨?_, fun A B hAB hw => ?_⟩
  · obtain ⟨A, B, hAB, hw⟩ := exists_C2_w12 hκ0 la lb
    exact ⟨A, B, fun n => ⟨(hAB n).1, (hAB n).2.1, (hAB n).2.2.2.1.trans hnorm,
      (hAB n).2.2.2.2.1.trans hb0⟩, hw⟩
  · have lA : ∀ n, LipI (π - θ - ε) (A n) := fun n =>
      LipI.of_contDiff ((hAB n).1.of_le (by norm_num))
    have lB : ∀ n, LipI (π - θ - ε) (B n) := fun n =>
      LipI.of_contDiff ((hAB n).2.1.of_le (by norm_num))
    have hc := ekContinuousW12 (θ := θ) hκ0 _ _ A B la lb lA lB hw
    rw [hQ]
    refine hc.congr fun n => ?_
    exact (hC (A n) (B n) (hAB n).1 (hAB n).2.1 (hAB n).2.2.1 (hAB n).2.2.2).symm

end AngledSofa.Paper.L184
