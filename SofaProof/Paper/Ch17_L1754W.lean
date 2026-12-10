import SofaProof.Paper.Ch17_L1754

/-!
# Lemma 17.5.4: the extension of (17.13) is continuous in `W^{1,2}`

Lemma 17.5.4 ends: "This gives the continuous extension of (17.13) to `W^{1,2}` data satisfying the
same endpoint conditions." The proof: "The new expression is continuous in `W^{1,2}`, since `q`
depends affinely on the data and `V` only on their traces."

`Ch17_L1754.lean` defines the new expression `Qsupp θ a b = J(q) + I_{e₂}(b; q(γ), V) +
I_{e₁}(a; V, q(0))` for data `d = (a, b)` and proves that it equals (17.13) on `C²` data with
`a(γ) = b(0) = ½` (`Qd_eq_Qsupp`). This file proves its continuity in the `W^{1,2}(0, γ)` norm.

As in `Ch09_L932W.lean`, `W^{1,2}` data are Lipschitz functions (`LipschitzWith` on `ℝ`; their
restrictions to `[0, γ]` are the Lipschitz functions there, a dense subspace of `W^{1,2}(0, γ)`),
with the norm `‖h‖ = (∫_0^γ (h² + h'²))^{1/2}` (`lemma932Wn 0 γ`). The continuity holds for all
Lipschitz data, with or without the endpoint conditions.

## Main results

* `Qsupp_decomp`: `Qsupp = ½ ∫ q × q′ + ½ ∫ (b² − b'²) + ½ ∫ (a² − a'²) + B(a(0), a(γ), b(0), b(γ))`
  with an explicit polynomial `B` (`bnd`) of the traces.
* `Qsupp_continuous`: **continuity in `W^{1,2}`** (ε–δ form): for every Lipschitz `(a, b)` and
  `ε > 0` there is `δ > 0` with `|Qsupp(a, b) − Qsupp(a', b')| < ε` for all Lipschitz `(a', b')`
  with `‖a − a'‖ + ‖b − b'‖ < δ`.

## Proof

Pointwise, almost everywhere, the integrands differ by at most `C n_Δ (n + n_Δ + 1)` where
`n = |a| + |ȧ| + |b| + |ḃ|` (`nrm`; the dot is the derivative) and `n_Δ` is the same for
the difference of the data (`bound_J`,
`abs_sq_sub_sq`). Cauchy–Schwarz (`lemma932W_cauchySchwarz`) bounds the integral by
`C ‖n_Δ‖_{L²} ‖n + n_Δ + 1‖_{L²}`, and `‖n_Δ‖_{L²} ≤ 2 (‖a − a'‖ + ‖b − b'‖)`. The traces are
controlled by the one-dimensional trace bound (`lemma932W_abs_le`), and `B` is continuous.
-/

noncomputable section

namespace AngledSofa.Paper.L1754W

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Obtuse AngledSofa.Obtuse.Concavity
open AngledSofa.Paper.L1754
open scoped RealInnerProductSpace NNReal

/-! ## Algebraic bounds -/

theorem lin4 (x y z w c1 c2 c3 c4 : ℝ) (h1 : |c1| ≤ 1) (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 1)
    (h4 : |c4| ≤ 1) : |x * c1 + y * c2 + z * c3 + w * c4| ≤ |x| + |y| + |z| + |w| := by
  calc |x * c1 + y * c2 + z * c3 + w * c4|
      ≤ |x * c1| + |y * c2| + |z * c3| + |w * c4| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ = |x| * |c1| + |y| * |c2| + |z| * |c3| + |w| * |c4| := by simp only [abs_mul]
    _ ≤ |x| * 1 + |y| * 1 + |z| * 1 + |w| * 1 := by gcongr
    _ = _ := by ring

/-- `|(x² − y²) − (x'² − y'²)| ≤ (|x − x'| + |y − y'|)(2|x| + 2|y| + |x − x'| + |y − y'|)`. -/
theorem abs_sq_sub_sq (x y x' y' : ℝ) :
    |(x ^ 2 - y ^ 2) - (x' ^ 2 - y' ^ 2)| ≤
      (|x - x'| + |y - y'|) * (2 * |x| + 2 * |y| + |x - x'| + |y - y'|) := by
  have e : (x ^ 2 - y ^ 2) - (x' ^ 2 - y' ^ 2) = (x - x') * (x + x') - (y - y') * (y + y') := by
    ring
  have hx : |x + x'| ≤ 2 * |x| + |x - x'| := by
    calc |x + x'| = |2 * x - (x - x')| := by ring_nf
      _ ≤ |2 * x| + |x - x'| := abs_sub _ _
      _ = 2 * |x| + |x - x'| := by rw [abs_mul, abs_two]
  have hy : |y + y'| ≤ 2 * |y| + |y - y'| := by
    calc |y + y'| = |2 * y - (y - y')| := by ring_nf
      _ ≤ |2 * y| + |y - y'| := abs_sub _ _
      _ = 2 * |y| + |y - y'| := by rw [abs_mul, abs_two]
  rw [e]
  have a1 := abs_nonneg (x - x')
  have a2 := abs_nonneg (y - y')
  have a3 := abs_nonneg x
  have a4 := abs_nonneg y
  calc _ ≤ |(x - x') * (x + x')| + |(y - y') * (y + y')| := abs_sub _ _
    _ = |x - x'| * |x + x'| + |y - y'| * |y + y'| := by rw [abs_mul, abs_mul]
    _ ≤ |x - x'| * (2 * |x| + |x - x'|) + |y - y'| * (2 * |y| + |y - y'|) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg a1 a2, mul_nonneg a1 a4, mul_nonneg a2 a3]

/-- The cross term: `|(u₁ p₂ − u₂ p₁) − (v₁ r₂ − v₂ r₁)| ≤ 2 E P + 2 (P + E) E`. -/
theorem bound_cross {u1 u2 p1 p2 v1 v2 r1 r2 E P : ℝ} (hu1 : |u1 - v1| ≤ E) (hu2 : |u2 - v2| ≤ E)
    (hp1 : |p1 - r1| ≤ E) (hp2 : |p2 - r2| ≤ E) (hP1 : |p1| ≤ P) (hP2 : |p2| ≤ P)
    (hU1 : |u1| ≤ P) (hU2 : |u2| ≤ P) :
    |(u1 * p2 - u2 * p1) - (v1 * r2 - v2 * r1)| ≤ 2 * E * P + 2 * (P + E) * E := by
  have e : (u1 * p2 - u2 * p1) - (v1 * r2 - v2 * r1) =
      (u1 - v1) * p2 + v1 * (p2 - r2) - ((u2 - v2) * p1 + v2 * (p1 - r1)) := by ring
  have hv1 : |v1| ≤ P + E := by
    have := abs_sub_abs_le_abs_sub u1 v1
    have := abs_sub_comm u1 v1
    have := abs_sub_abs_le_abs_sub v1 u1
    linarith
  have hv2 : |v2| ≤ P + E := by
    have := abs_sub_abs_le_abs_sub v2 u2
    have := abs_sub_comm u2 v2
    linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans hu1
  have hP : 0 ≤ P := (abs_nonneg _).trans hP1
  have hPE : 0 ≤ P + E := by linarith
  rw [e]
  calc _ ≤ |(u1 - v1) * p2 + v1 * (p2 - r2)| + |(u2 - v2) * p1 + v2 * (p1 - r1)| := abs_sub _ _
    _ ≤ (|u1 - v1| * |p2| + |v1| * |p2 - r2|) + (|u2 - v2| * |p1| + |v2| * |p1 - r1|) := by
        gcongr <;> exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (E * P + (P + E) * E) + (E * P + (P + E) * E) := by
        gcongr
    _ = _ := by ring

/-- The pointwise bound for the integrand `q × q′` of `J(q)` (in the coordinates of `qd1`,
`qd2` and their derivatives, with `iv = 1/s`, `k = 1/(1 + c)`). -/
theorem bound_J {iv k st ct sT cT A A1 B B1 A' A1' B' B1' : ℝ} (hiv : 0 ≤ iv) (hk : 0 ≤ k)
    (h1 : |st| ≤ 1) (h2 : |ct| ≤ 1) (h3 : |sT| ≤ 1) (h4 : |cT| ≤ 1) :
    |(((A * ct - B * cT) * iv - k * (sT + st)) *
          ((A1 * st + A * ct - (B1 * sT + B * cT)) * iv - k * (sT + st)) -
        ((A * st - B * sT) * iv - k * (-cT - ct)) *
          ((A1 * ct - A * st - (B1 * cT - B * sT)) * iv - k * (cT + ct))) -
      (((A' * ct - B' * cT) * iv - k * (sT + st)) *
          ((A1' * st + A' * ct - (B1' * sT + B' * cT)) * iv - k * (sT + st)) -
        ((A' * st - B' * sT) * iv - k * (-cT - ct)) *
          ((A1' * ct - A' * st - (B1' * cT - B' * sT)) * iv - k * (cT + ct)))| ≤
      4 * iv * (iv + 2 * k) *
        ((|A - A'| + |A1 - A1'| + |B - B'| + |B1 - B1'|) *
          ((|A| + |A1| + |B| + |B1|) + (|A - A'| + |A1 - A1'| + |B - B'| + |B1 - B1'|) + 1)) := by
  set nD := |A - A'| + |A1 - A1'| + |B - B'| + |B1 - B1'| with hnD
  set nd := |A| + |A1| + |B| + |B1| with hnd
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have n1 : |-st| ≤ 1 := by rwa [abs_neg]
  have n3 : |-sT| ≤ 1 := by rwa [abs_neg]
  have n4 : |-cT| ≤ 1 := by rwa [abs_neg]
  have hw : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |k * (x + y)| ≤ 2 * k := fun x y hx hy => by
    rw [abs_mul, abs_of_nonneg hk]
    have := (abs_add_le x y).trans (add_le_add hx hy)
    nlinarith
  have hD : ∀ c1 c2 c3 c4 : ℝ, |c1| ≤ 1 → |c2| ≤ 1 → |c3| ≤ 1 → |c4| ≤ 1 →
      |iv * ((A - A') * c1 + (A1 - A1') * c2 + (B - B') * c3 + (B1 - B1') * c4)| ≤ iv * nD :=
    fun c1 c2 c3 c4 k1 k2 k3 k4 => by
      rw [abs_mul, abs_of_nonneg hiv]
      exact mul_le_mul_of_nonneg_left (lin4 _ _ _ _ _ _ _ _ k1 k2 k3 k4) hiv
  have hS : ∀ c1 c2 c3 c4 x y : ℝ, |c1| ≤ 1 → |c2| ≤ 1 → |c3| ≤ 1 → |c4| ≤ 1 → |x| ≤ 1 →
      |y| ≤ 1 → |iv * (A * c1 + A1 * c2 + B * c3 + B1 * c4) - k * (x + y)| ≤ iv * nd + 2 * k :=
    fun c1 c2 c3 c4 x y k1 k2 k3 k4 hx hy => by
      refine (abs_sub _ _).trans (add_le_add ?_ (hw x y hx hy))
      rw [abs_mul, abs_of_nonneg hiv]
      exact mul_le_mul_of_nonneg_left (lin4 _ _ _ _ _ _ _ _ k1 k2 k3 k4) hiv
  have key := bound_cross (E := iv * nD) (P := iv * nd + 2 * k)
    (u1 := (A * ct - B * cT) * iv - k * (sT + st)) (v1 := (A' * ct - B' * cT) * iv - k * (sT + st))
    (u2 := (A * st - B * sT) * iv - k * (-cT - ct)) (v2 := (A' * st - B' * sT) * iv - k * (-cT - ct))
    (p1 := (A1 * ct - A * st - (B1 * cT - B * sT)) * iv - k * (cT + ct))
    (r1 := (A1' * ct - A' * st - (B1' * cT - B' * sT)) * iv - k * (cT + ct))
    (p2 := (A1 * st + A * ct - (B1 * sT + B * cT)) * iv - k * (sT + st))
    (r2 := (A1' * st + A' * ct - (B1' * sT + B' * cT)) * iv - k * (sT + st))
    (by convert hD ct 0 (-cT) 0 h2 h0 n4 h0 using 2; ring)
    (by convert hD st 0 (-sT) 0 h1 h0 n3 h0 using 2; ring)
    (by convert hD (-st) ct sT (-cT) n1 h2 h3 n4 using 2; ring)
    (by convert hD ct st (-cT) (-sT) h2 h1 n4 n3 using 2; ring)
    (by convert hS (-st) ct sT (-cT) cT ct n1 h2 h3 n4 h4 h2 using 2; ring)
    (by convert hS ct st (-cT) (-sT) sT st h2 h1 n4 n3 h3 h1 using 2; ring)
    (by convert hS ct 0 (-cT) 0 sT st h2 h0 n4 h0 h3 h1 using 2; ring)
    (by convert hS st 0 (-sT) 0 (-cT) (-ct) h1 h0 n3 h0 n4 (by rwa [abs_neg]) using 2; ring)
  refine key.trans (le_of_sub_nonneg ?_)
  have hnD0 : 0 ≤ nD := by positivity
  have hnd0 : 0 ≤ nd := by positivity
  have e : 4 * iv * (iv + 2 * k) * (nD * (nd + nD + 1)) -
      (2 * (iv * nD) * (iv * nd + 2 * k) + 2 * (iv * nd + 2 * k + iv * nD) * (iv * nD)) =
      4 * iv * nD * (iv * nD / 2 + iv + 2 * k * nd + 2 * k * nD) := by ring
  rw [e]
  positivity

/-! ## The decomposition of `Qsupp` -/

/-- The inner corner `q(t)` of data with values `x = a(t)`, `y = b(t)`. -/
def qpt (θ t x y : ℝ) : ℝ² :=
  !₂[(x * cos t - y * cos (θ + t)) / sin θ - (1 + cos θ)⁻¹ * (sin (θ + t) + sin t),
    (x * sin t - y * sin (θ + t)) / sin θ - (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t)]

/-- The tip `V` of data with `a(0) = a0`, `b(γ) = bγ`. -/
def tpt (θ a0 bγ : ℝ) : ℝ² := !₂[(a0 + bγ) / (2 * sin θ), (bγ - a0) / (2 * cos θ)]

/-- The boundary terms of `Qsupp`, a polynomial in the traces `a(0), a(γ), b(0), b(γ)`. -/
def bnd (θ a0 aγ b0 bγ : ℝ) : ℝ :=
  (1 / 2) * (bγ * ⟪tpt θ a0 bγ, v2 (π - θ)⟫ - b0 * ⟪qpt θ (π - θ) aγ bγ, v2 0⟫) +
    (1 / 2) * (aγ * ⟪qpt θ 0 a0 b0, v1 θ (π - θ)⟫ - a0 * ⟪tpt θ a0 bγ, v1 θ 0⟫)

/-- `∫_0^γ q × q′` for the inner corner `q` of data `(a, b)`. -/
def TJ (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π - θ),
    (L184.qd1 θ a b t * deriv (L184.qd2 θ a b) t - L184.qd2 θ a b t * deriv (L184.qd1 θ a b) t)

/-- `∫_0^γ (f² − f'²)`. -/
def Tq (θ : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..(π - θ), (f t ^ 2 - deriv f t ^ 2)

theorem qdPt_eq (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : qdPt θ a b t = qpt θ t (a t) (b t) := rfl

theorem tipV_eq (θ : ℝ) (a b : ℝ → ℝ) : Lem1751.tipV θ a b = tpt θ (a 0) (b (π - θ)) := rfl

theorem Qsupp_decomp (θ : ℝ) (a b : ℝ → ℝ) :
    Qsupp θ a b = (1 / 2) * TJ θ a b + (1 / 2) * Tq θ b + (1 / 2) * Tq θ a +
      bnd θ (a 0) (a (π - θ)) (b 0) (b (π - θ)) := by
  rw [Qsupp, curveJab, Ie2_eq, Ie1_eq, qdPt_eq, qdPt_eq, tipV_eq, bnd, TJ, Tq, Tq]
  ring

theorem continuous_bnd (θ : ℝ) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => bnd θ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [bnd, inner_v2', inner_v1', qpt, tpt, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

/-! ## Integral estimates -/

/-- `n(a, b)(t) = |a(t)| + |a'(t)| + |b(t)| + |b'(t)|`. -/
def nrm (a b : ℝ → ℝ) (t : ℝ) : ℝ := |a t| + |deriv a t| + |b t| + |deriv b t|

theorem nrm_nonneg (a b : ℝ → ℝ) (t : ℝ) : 0 ≤ nrm a b t := by unfold nrm; positivity

theorem bm_abs {L : ℝ} {F : ℝ → ℝ} (hF : BM L F) : BM L fun t => |F t| := by
  obtain ⟨h, M, hM⟩ := hF
  exact ⟨h.norm.congr (Eventually.of_forall fun t => Real.norm_eq_abs _), M,
    fun t ht => by rw [abs_abs]; exact hM t ht⟩

theorem bm_nrm {L : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) : BM L (nrm a b) :=
  (((bm_abs (BM.of_lip la)).add (bm_abs (BM.deriv la))).add (bm_abs (BM.of_lip lb))).add
    (bm_abs (BM.deriv lb))

theorem lipI_of {L : ℝ} {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) : LipI L f :=
  ⟨K, hf.lipschitzOnWith⟩

/-- The generic estimate: a pointwise bound `|F − G| ≤ C n_Δ (n + n_Δ + 1)` and Cauchy–Schwarz. -/
theorem est {γ : ℝ} (hγ : 0 ≤ γ) {F G nd nD : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (bF : BM γ F)
    (bG : BM γ G) (bd : BM γ nd) (bD : BM γ nD)
    (h : ∀ᵐ t, |F t - G t| ≤ C * (nD t * (nd t + nD t + 1))) :
    |(∫ t in (0 : ℝ)..γ, F t) - ∫ t in (0 : ℝ)..γ, G t| ≤
      C * (√(∫ t in (0 : ℝ)..γ, nD t ^ 2) * √(∫ t in (0 : ℝ)..γ, (nd t + nD t + 1) ^ 2)) := by
  rw [← intervalIntegral.integral_sub (bF.ii hγ) (bG.ii hγ)]
  have b1 : BM γ fun t => nd t + nD t + 1 := (bd.add bD).add (BM.const γ 1)
  have bP : BM γ fun t => nD t * (nd t + nD t + 1) := bD.mul b1
  calc |∫ t in (0 : ℝ)..γ, (F t - G t)| ≤ ∫ t in (0 : ℝ)..γ, |F t - G t| :=
        intervalIntegral.abs_integral_le_integral_abs hγ
    _ ≤ ∫ t in (0 : ℝ)..γ, C * (nD t * (nd t + nD t + 1)) :=
        intervalIntegral.integral_mono_ae hγ (bm_abs (bF.sub bG) |>.ii hγ)
          ((bP.const_mul C).ii hγ) h
    _ = C * ∫ t in (0 : ℝ)..γ, nD t * (nd t + nD t + 1) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (lemma932W_cauchySchwarz hγ ((bD.pow 2).ii hγ) ((b1.pow 2).ii hγ) (bP.ii hγ))) hC

/-- `∫ n(a, b)² ≤ 4 (‖a‖² + ‖b‖²)`. -/
theorem int_nrm_sq {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℝ → ℝ} {La Lb : ℝ≥0} (ha : LipschitzWith La a)
    (hb : LipschitzWith Lb b) :
    ∫ t in (0 : ℝ)..γ, nrm a b t ^ 2 ≤ 4 * (lemma932Wn 0 γ a ^ 2 + lemma932Wn 0 γ b ^ 2) := by
  rw [lemma932W_sq_Wn hγ, lemma932W_sq_Wn hγ,
    ← intervalIntegral.integral_add (lemma932W_ii_E ha 0 γ) (lemma932W_ii_E hb 0 γ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hγ (((bm_nrm (lipI_of ha) (lipI_of hb)).pow 2).ii hγ)
    (((lemma932W_ii_E ha 0 γ).add (lemma932W_ii_E hb 0 γ)).const_mul 4) fun t _ => ?_
  simp only [nrm]
  nlinarith [sq_abs (a t), sq_abs (deriv a t), sq_abs (b t), sq_abs (deriv b t),
    sq_nonneg (|a t| - |deriv a t|), sq_nonneg (|a t| - |b t|), sq_nonneg (|a t| - |deriv b t|),
    sq_nonneg (|deriv a t| - |b t|), sq_nonneg (|deriv a t| - |deriv b t|),
    sq_nonneg (|b t| - |deriv b t|)]

/-! ## Pointwise bounds -/

theorem sq_core {x y x' y' nd nD : ℝ} (hd : |x| + |y| ≤ nd) (hD : |x - x'| + |y - y'| ≤ nD) :
    |(x ^ 2 - y ^ 2) - (x' ^ 2 - y' ^ 2)| ≤ 2 * (nD * (nd + nD + 1)) := by
  have h0 : 0 ≤ |x - x'| + |y - y'| := by positivity
  have hnD : 0 ≤ nD := h0.trans hD
  refine (abs_sq_sub_sq x y x' y').trans ?_
  calc (|x - x'| + |y - y'|) * (2 * |x| + 2 * |y| + |x - x'| + |y - y'|)
      ≤ nD * (2 * nd + nD) := by
        refine mul_le_mul hD (by linarith) (by positivity) hnD
    _ ≤ 2 * (nD * (nd + nD + 1)) := by nlinarith

theorem ae_bound_Ta {a b a' b' : ℝ → ℝ} {La La' : ℝ≥0} (ha : LipschitzWith La a)
    (ha' : LipschitzWith La' a') :
    ∀ᵐ t, |(a t ^ 2 - deriv a t ^ 2) - (a' t ^ 2 - deriv a' t ^ 2)| ≤
      2 * (nrm (fun t => a t - a' t) (fun t => b t - b' t) t *
        (nrm a b t + nrm (fun t => a t - a' t) (fun t => b t - b' t) t + 1)) := by
  filter_upwards [lemma932W_ae_deriv_sub ha ha'] with t ht
  refine sq_core ?_ ?_
  · simp only [nrm]; linarith [abs_nonneg (b t), abs_nonneg (deriv b t)]
  · simp only [nrm, ht]
    linarith [abs_nonneg (b t - b' t), abs_nonneg (deriv (fun t => b t - b' t) t)]

theorem ae_bound_Tb {a b a' b' : ℝ → ℝ} {Lb Lb' : ℝ≥0} (hb : LipschitzWith Lb b)
    (hb' : LipschitzWith Lb' b') :
    ∀ᵐ t, |(b t ^ 2 - deriv b t ^ 2) - (b' t ^ 2 - deriv b' t ^ 2)| ≤
      2 * (nrm (fun t => a t - a' t) (fun t => b t - b' t) t *
        (nrm a b t + nrm (fun t => a t - a' t) (fun t => b t - b' t) t + 1)) := by
  filter_upwards [lemma932W_ae_deriv_sub hb hb'] with t ht
  refine sq_core ?_ ?_
  · simp only [nrm]; linarith [abs_nonneg (a t), abs_nonneg (deriv a t)]
  · simp only [nrm, ht]
    linarith [abs_nonneg (a t - a' t), abs_nonneg (deriv (fun t => a t - a' t) t)]

theorem deriv_qd1 (θ : ℝ) {a b : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    deriv (L184.qd1 θ a b) t = (deriv a t * cos t - a t * sin t -
      (deriv b t * cos (θ + t) - b t * sin (θ + t))) * (sin θ)⁻¹ -
        (1 + cos θ)⁻¹ * (cos (θ + t) + cos t) := by
  have := (((ha.hasDerivAt.mul (hasDerivAt_cos t)).sub
    (hb.hasDerivAt.mul (Identity.hasDerivAt_cos_add θ t))).div_const (sin θ)).sub
    (((Identity.hasDerivAt_sin_add θ t).add (hasDerivAt_sin t)).const_mul ((1 + cos θ)⁻¹))
  have h' : HasDerivAt (L184.qd1 θ a b) _ t :=
    this.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [h'.deriv]; simp only [div_eq_mul_inv]; ring

theorem deriv_qd2 (θ : ℝ) {a b : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    deriv (L184.qd2 θ a b) t = (deriv a t * sin t + a t * cos t -
      (deriv b t * sin (θ + t) + b t * cos (θ + t))) * (sin θ)⁻¹ -
        (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) := by
  have := (((ha.hasDerivAt.mul (hasDerivAt_sin t)).sub
    (hb.hasDerivAt.mul (Identity.hasDerivAt_sin_add θ t))).div_const (sin θ)).sub
    ((((Identity.hasDerivAt_cos_add θ t).neg).sub (hasDerivAt_cos t)).const_mul ((1 + cos θ)⁻¹))
  have h' : HasDerivAt (L184.qd2 θ a b) _ t :=
    this.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [h'.deriv]; simp only [div_eq_mul_inv]; ring

/-- The constant of the pointwise bound for `q × q′`. -/
def CJ (θ : ℝ) : ℝ := 4 * (sin θ)⁻¹ * ((sin θ)⁻¹ + 2 * (1 + cos θ)⁻¹)

theorem ae_bound_TJ {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b a' b' : ℝ → ℝ}
    {La Lb La' Lb' : ℝ≥0} (ha : LipschitzWith La a) (hb : LipschitzWith Lb b)
    (ha' : LipschitzWith La' a') (hb' : LipschitzWith Lb' b') :
    ∀ᵐ t, |(L184.qd1 θ a b t * deriv (L184.qd2 θ a b) t -
          L184.qd2 θ a b t * deriv (L184.qd1 θ a b) t) -
        (L184.qd1 θ a' b' t * deriv (L184.qd2 θ a' b') t -
          L184.qd2 θ a' b' t * deriv (L184.qd1 θ a' b') t)| ≤
      CJ θ * (nrm (fun t => a t - a' t) (fun t => b t - b' t) t *
        (nrm a b t + nrm (fun t => a t - a' t) (fun t => b t - b' t) t + 1)) := by
  have hs := Crossings.sinθ_pos h0 h1
  have hc := Crossings.onePlusCos_pos h0 h1
  filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt, ha'.ae_differentiableAt,
    hb'.ae_differentiableAt, lemma932W_ae_deriv_sub ha ha', lemma932W_ae_deriv_sub hb hb']
    with t da db da' db' hda hdb
  rw [deriv_qd1 θ da db, deriv_qd2 θ da db, deriv_qd1 θ da' db', deriv_qd2 θ da' db']
  have key := bound_J (iv := (sin θ)⁻¹) (k := (1 + cos θ)⁻¹) (st := sin t) (ct := cos t)
    (sT := sin (θ + t)) (cT := cos (θ + t)) (A := a t) (A1 := deriv a t) (B := b t)
    (B1 := deriv b t) (A' := a' t) (A1' := deriv a' t) (B' := b' t) (B1' := deriv b' t)
    (inv_nonneg.2 hs.le) (inv_nonneg.2 hc.le) (abs_sin_le_one t) (abs_cos_le_one t)
    (abs_sin_le_one _) (abs_cos_le_one _)
  simp only [L184.qd1, L184.qd2, L184.yL1, L184.yL2, div_eq_mul_inv, nrm, hda, hdb, CJ]
  convert key using 3

/-! ## Continuity -/

/-- **Lemma 17.5.4, the extension is continuous in `W^{1,2}`** (ε–δ form). For `π/2 < θ < π`
and Lipschitz data `(a, b)`, the expression `Qsupp θ a b = J(q) + I_{e₂}(b; q(γ), V) +
I_{e₁}(a; V, q(0))` is continuous at `(a, b)` for the `W^{1,2}(0, γ)` norm: for every `ε > 0` there
is `δ > 0` such that `|Qsupp(a, b) − Qsupp(a', b')| < ε` for all Lipschitz `(a', b')` with
`‖a − a'‖ + ‖b − b'‖ < δ`. With `Qd_eq_Qsupp` (it equals (17.13) on `C²` data with
`a(γ) = b(0) = ½`, which are dense), it is the continuous extension of (17.13). -/
theorem Qsupp_continuous {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ} {La Lb : ℝ≥0}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) :
    ∀ ε > 0, ∃ δ > 0, ∀ (a' b' : ℝ → ℝ) (La' Lb' : ℝ≥0), LipschitzWith La' a' →
      LipschitzWith Lb' b' →
      lemma932Wn 0 (π - θ) (fun t => a t - a' t) + lemma932Wn 0 (π - θ) (fun t => b t - b' t) < δ →
        |Qsupp θ a b - Qsupp θ a' b'| < ε := by
  intro ε hε
  have hγ : 0 < π - θ := by linarith
  have hs := Crossings.sinθ_pos h0 h1
  have hc := Crossings.onePlusCos_pos h0 h1
  set γ := π - θ with hγdef
  set S := √(1 + 1 / (γ - 0))
  have hS : 0 ≤ S := sqrt_nonneg _
  set Na := lemma932Wn 0 γ a
  set Nb := lemma932Wn 0 γ b
  set R := √(3 * (4 * (Na ^ 2 + Nb ^ 2) + 4 + γ))
  have hR : 0 ≤ R := sqrt_nonneg _
  have hCJ : 0 ≤ CJ θ := by unfold CJ; positivity
  -- the boundary polynomial
  obtain ⟨δB, hδB, hB⟩ := Metric.continuous_iff.1 (continuous_bnd θ)
    (a 0, a γ, b 0, b γ) (ε / 2) (by positivity)
  set δ := min 1 (min (δB / (S + 1)) (ε / (2 * ((CJ θ + 4) * R + 1))))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun a' b' La' Lb' ha' hb' hX => ?_⟩
  set da : ℝ → ℝ := fun t => a t - a' t
  set db : ℝ → ℝ := fun t => b t - b' t
  have hda : LipschitzWith (La + La') da := ha.sub ha'
  have hdb : LipschitzWith (Lb + Lb') db := hb.sub hb'
  set X := lemma932Wn 0 γ da + lemma932Wn 0 γ db
  have hX0 : 0 ≤ X := add_nonneg (lemma932W_Wn_nonneg _ _ _) (lemma932W_Wn_nonneg _ _ _)
  have hX1 : X < 1 := hX.trans_le (min_le_left _ _)
  have hX2 : X < δB / (S + 1) := hX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hX3 : X < ε / (2 * ((CJ θ + 4) * R + 1)) :=
    hX.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the `L²` norms of `n_Δ` and `n + n_Δ + 1`
  have la := lipI_of (L := γ) ha
  have lb := lipI_of (L := γ) hb
  have lda := lipI_of (L := γ) hda
  have ldb := lipI_of (L := γ) hdb
  have bd := bm_nrm la lb
  have bD := bm_nrm lda ldb
  have hD2 : √(∫ t in (0 : ℝ)..γ, nrm da db t ^ 2) ≤ 2 * X := by
    have k := int_nrm_sq hγ.le hda hdb
    have n1 := lemma932W_Wn_nonneg 0 γ da
    have n2 := lemma932W_Wn_nonneg 0 γ db
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * X)]
    refine sqrt_le_sqrt (k.trans ?_)
    simp only [X]; nlinarith
  have hd2 : √(∫ t in (0 : ℝ)..γ, (nrm a b t + nrm da db t + 1) ^ 2) ≤ R := by
    refine sqrt_le_sqrt ?_
    have k1 := int_nrm_sq hγ.le ha hb
    have k2 := int_nrm_sq hγ.le hda hdb
    have n1 := lemma932W_Wn_nonneg 0 γ da
    have n2 := lemma932W_Wn_nonneg 0 γ db
    have hint : ∫ t in (0 : ℝ)..γ, (nrm a b t + nrm da db t + 1) ^ 2 ≤
        ∫ t in (0 : ℝ)..γ, 3 * (nrm a b t ^ 2 + nrm da db t ^ 2 + 1) :=
      intervalIntegral.integral_mono_on hγ.le ((((bd.add bD).add (BM.const γ 1)).pow 2).ii hγ.le)
        ((((bd.pow 2).add (bD.pow 2)).add (BM.const γ 1)).const_mul 3 |>.ii hγ.le)
        fun t _ => by
          nlinarith [sq_nonneg (nrm a b t - nrm da db t), sq_nonneg (nrm a b t - 1),
            sq_nonneg (nrm da db t - 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (((bd.pow 2).add (bD.pow 2)).ii hγ.le) intervalIntegrable_const,
      intervalIntegral.integral_add ((bd.pow 2).ii hγ.le) ((bD.pow 2).ii hγ.le),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint
    have hXX : lemma932Wn 0 γ da ^ 2 + lemma932Wn 0 γ db ^ 2 ≤ 1 := by
      simp only [X] at hX1; nlinarith
    nlinarith
  have hE : ∀ C : ℝ, 0 ≤ C →
      C * (√(∫ t in (0 : ℝ)..γ, nrm da db t ^ 2) *
        √(∫ t in (0 : ℝ)..γ, (nrm a b t + nrm da db t + 1) ^ 2)) ≤ C * (2 * X * R) :=
    fun C hC => mul_le_mul_of_nonneg_left (mul_le_mul hD2 hd2 (sqrt_nonneg _) (by positivity)) hC
  -- the three integrals
  have eJ := est hγ.le hCJ
    ((((BM.of_lip (P1851e.lipI_qd1 la lb)).mul (BM.deriv (P1851e.lipI_qd2 la lb)))).sub
      ((BM.of_lip (P1851e.lipI_qd2 la lb)).mul (BM.deriv (P1851e.lipI_qd1 la lb))))
    ((((BM.of_lip (P1851e.lipI_qd1 (lipI_of ha') (lipI_of hb'))).mul
      (BM.deriv (P1851e.lipI_qd2 (lipI_of ha') (lipI_of hb'))))).sub
      ((BM.of_lip (P1851e.lipI_qd2 (lipI_of ha') (lipI_of hb'))).mul
        (BM.deriv (P1851e.lipI_qd1 (lipI_of ha') (lipI_of hb')))))
    bd bD (ae_bound_TJ h0 h1 ha hb ha' hb')
  have eA := est hγ.le (by norm_num : (0 : ℝ) ≤ 2)
    (((BM.of_lip la).pow 2).sub ((BM.deriv la).pow 2))
    (((BM.of_lip (lipI_of (L := γ) ha')).pow 2).sub ((BM.deriv (lipI_of (L := γ) ha')).pow 2))
    bd bD (ae_bound_Ta (b := b) (b' := b') ha ha')
  have eB := est hγ.le (by norm_num : (0 : ℝ) ≤ 2)
    (((BM.of_lip lb).pow 2).sub ((BM.deriv lb).pow 2))
    (((BM.of_lip (lipI_of (L := γ) hb')).pow 2).sub ((BM.deriv (lipI_of (L := γ) hb')).pow 2))
    bd bD (ae_bound_Tb (a := a) (a' := a') hb hb')
  -- the traces
  have htr : ∀ x ∈ Icc (0 : ℝ) γ, ∀ (f : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L f →
      lemma932Wn 0 γ f ≤ X → |f x| < δB := fun x hx f L hf hfX => by
    have k := lemma932W_abs_le hf hγ hx
    have : S * X < δB := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < S + 1)).1 hX2
      nlinarith
    calc |f x| ≤ S * lemma932Wn 0 γ f := k
      _ ≤ S * X := mul_le_mul_of_nonneg_left hfX hS
      _ < δB := this
  have hXa : lemma932Wn 0 γ da ≤ X := le_add_of_nonneg_right (lemma932W_Wn_nonneg _ _ _)
  have hXb : lemma932Wn 0 γ db ≤ X := le_add_of_nonneg_left (lemma932W_Wn_nonneg _ _ _)
  have h0γ : (0 : ℝ) ∈ Icc (0 : ℝ) γ := ⟨le_rfl, hγ.le⟩
  have hγγ : γ ∈ Icc (0 : ℝ) γ := ⟨hγ.le, le_rfl⟩
  have hBd := hB (a' 0, a' γ, b' 0, b' γ) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
    · rw [abs_sub_comm]; exact htr 0 h0γ da _ hda hXa
    · rw [abs_sub_comm]; exact htr γ hγγ da _ hda hXa
    · rw [abs_sub_comm]; exact htr 0 h0γ db _ hdb hXb
    · rw [abs_sub_comm]; exact htr γ hγγ db _ hdb hXb)
  rw [Real.dist_eq, abs_sub_comm] at hBd
  -- assemble
  rw [Qsupp_decomp, Qsupp_decomp]
  have e : (1 / 2 * TJ θ a b + 1 / 2 * Tq θ b + 1 / 2 * Tq θ a + bnd θ (a 0) (a γ) (b 0) (b γ)) -
      (1 / 2 * TJ θ a' b' + 1 / 2 * Tq θ b' + 1 / 2 * Tq θ a' +
        bnd θ (a' 0) (a' γ) (b' 0) (b' γ)) =
      1 / 2 * (TJ θ a b - TJ θ a' b') + 1 / 2 * (Tq θ b - Tq θ b') +
        1 / 2 * (Tq θ a - Tq θ a') +
        (bnd θ (a 0) (a γ) (b 0) (b γ) - bnd θ (a' 0) (a' γ) (b' 0) (b' γ)) := by ring
  rw [e]
  have kJ := eJ.trans (hE _ hCJ)
  have kA := eA.trans (hE _ (by norm_num))
  have kB := eB.trans (hE _ (by norm_num))
  simp only [TJ, Tq, ← hγdef] at kJ kA kB ⊢
  have hfin : (CJ θ + 4) * X * R < ε / 2 := by
    have hpos : 0 < 2 * ((CJ θ + 4) * R + 1) := by positivity
    have := (lt_div_iff₀ hpos).1 hX3
    nlinarith [mul_nonneg hX0 hR, mul_nonneg (mul_nonneg hCJ hX0) hR]
  calc _ ≤ |1 / 2 * ((∫ t in (0 : ℝ)..γ, (L184.qd1 θ a b t * deriv (L184.qd2 θ a b) t -
          L184.qd2 θ a b t * deriv (L184.qd1 θ a b) t)) -
          ∫ t in (0 : ℝ)..γ, (L184.qd1 θ a' b' t * deriv (L184.qd2 θ a' b') t -
          L184.qd2 θ a' b' t * deriv (L184.qd1 θ a' b') t))| +
        |1 / 2 * ((∫ t in (0 : ℝ)..γ, (b t ^ 2 - deriv b t ^ 2)) -
          ∫ t in (0 : ℝ)..γ, (b' t ^ 2 - deriv b' t ^ 2))| +
        |1 / 2 * ((∫ t in (0 : ℝ)..γ, (a t ^ 2 - deriv a t ^ 2)) -
          ∫ t in (0 : ℝ)..γ, (a' t ^ 2 - deriv a' t ^ 2))| +
        |bnd θ (a 0) (a γ) (b 0) (b γ) - bnd θ (a' 0) (a' γ) (b' 0) (b' γ)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_add_le _ _
    _ < (CJ θ + 4) * X * R + ε / 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have : 1 / 2 * (CJ θ * (2 * X * R)) + 1 / 2 * (2 * (2 * X * R)) +
            1 / 2 * (2 * (2 * X * R)) = (CJ θ + 4) * X * R := by ring
        linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end AngledSofa.Paper.L1754W
