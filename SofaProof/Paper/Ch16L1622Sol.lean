import SofaProof.FiveSofa.L1621LemResp

/-!
# Lemma 16.2.2, part 1: the moment solution at prescribed lengths as a function of the cut

Section 16.1 fixes the angle (through `a = |c|` and `s`), the length `L` and the cut `d`, and
solves the two moment equations (R, I) for the initial values `u = X(0)`, `v = Y(0)` of the two
arms (Lemma 16.1.1). To vary the cut (Lemma 16.2.2) we need this solution as an explicit function
of `d`. This file provides it.

* `pw_identity`: one integration by parts on `[0, d]` and on `[d, L]`. It gives the endpoint
  responses of Section 16.1.2 for a forcing that is continuous on each piece. Instances are
  `W^k` (the sine moment), `K^k` (the cosine moment) and `P^k` (the final value), all from
  `L1621LemResp.lean`.
* The arms: `Xu` (first arm), `Y1`/`Y2` (reflected arm before/after the cut).
* The solution: `uSol` (from (16.6), `s u = -∫ K^k f∗`), `vSol` (`1 - v = ∫ W^k f∗`),
  `VSol` (`V - 1 = ∫ P^k f∗`). `Mden = s D∗` is the denominator of Lemma 16.1.1.
* `Prm.setup` (existence): the solution arms form a `MomentSetup`, so (R, I) hold.
  `Prm.unique` (uniqueness): any arms solving the arm equations and (R, I) have
  `u = uSol`, `v = vSol` and final value `VSol`.
* `Prm.uSol_pos`, `Prm.Mden_pos`: `u > 0` and `D∗ > 0` (Lemma 16.1.1).

The standing hypotheses `Prm a s L` are `s² + a² = 1`, `0 ≤ a < 7/20`, `0 < L ≤ 0.966`. They hold
on `[π/2, θ₂]` with `L ≤ H_max = θ₂/2`.
-/

noncomputable section

namespace AngledSofa.Paper.L1622

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621 AngledSofa.FiveSofa.Moments

/-! ## A piecewise integration by parts -/

theorem piece_identity {κ α β a b : ℝ} {g g' y F : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, g' x = -κ * g x + α * cos x + β * sin x)
    (hy : ∀ x, HasDerivAt y (κ * y x + F x) x) (hF : Continuous F) :
    α * (∫ x in a..b, y x * cos x) + β * (∫ x in a..b, y x * sin x) +
        ∫ x in a..b, g x * F x = g b * y b - g a * y a := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => g x * y x)
      (α * (y x * cos x) + β * (y x * sin x) + g x * F x) x := by
    intro x _
    refine ((hg x).mul (hy x)).congr_deriv ?_
    rw [hg']; ring
  have hI := integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul, integral_const_mul] at hI
  exact hI

/-- **The piecewise integration by parts.** For `g' = -κ g + α cos + β sin` and
`y_i' = κ y_i + F_i`, continuous at the cut (`y₁ d = y₂ d`), the moments of the arm
(`y₁` on `[0, d]`, `y₂` on `[d, L]`) satisfy
`α ∫ y cos + β ∫ y sin + ∫ g F = g(L) y₂(L) - g(0) y₁(0)`. -/
theorem pw_identity {κ α β d L : ℝ} {g g' y₁ y₂ F₁ F₂ : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, g' x = -κ * g x + α * cos x + β * sin x)
    (hy₁ : ∀ x, HasDerivAt y₁ (κ * y₁ x + F₁ x) x) (hy₂ : ∀ x, HasDerivAt y₂ (κ * y₂ x + F₂ x) x)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hj : y₁ d = y₂ d) :
    α * ((∫ x in (0 : ℝ)..d, y₁ x * cos x) + ∫ x in d..L, y₂ x * cos x) +
        β * ((∫ x in (0 : ℝ)..d, y₁ x * sin x) + ∫ x in d..L, y₂ x * sin x) +
        ((∫ x in (0 : ℝ)..d, g x * F₁ x) + ∫ x in d..L, g x * F₂ x) =
      g L * y₂ L - g 0 * y₁ 0 := by
  have h1 := piece_identity (a := 0) (b := d) hg hg' hy₁ hF₁
  have h2 := piece_identity (a := d) (b := L) hg hg' hy₂ hF₂
  rw [hj] at h1
  linear_combination h1 + h2

/-- Splitting a moment of the piecewise arm at the cut. -/
theorem pw_split {d L : ℝ} (hd0 : 0 ≤ d) (hdL : d ≤ L) {Y₁ Y₂ w : ℝ → ℝ}
    (h₁ : Continuous Y₁) (h₂ : Continuous Y₂) (hw : Continuous w) (hj : Y₁ d = Y₂ d) :
    ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * w x =
      (∫ x in (0 : ℝ)..d, (Y₁ x - 1) * w x) + ∫ x in d..L, (Y₂ x - 1) * w x := by
  have e1 : ∫ x in (0 : ℝ)..d, (pw d Y₁ Y₂ x - 1) * w x = ∫ x in (0 : ℝ)..d, (Y₁ x - 1) * w x :=
    integral_congr fun x hx => by
      rw [uIcc_of_le hd0] at hx
      simp only [pw, if_pos hx.2]
  have e2 : ∫ x in d..L, (pw d Y₁ Y₂ x - 1) * w x = ∫ x in d..L, (Y₂ x - 1) * w x :=
    integral_congr fun x hx => by
      rw [uIcc_of_le hdL] at hx
      rcases eq_or_lt_of_le hx.1 with e | e
      · subst e; simp only [pw, le_refl, if_true, hj]
      · simp only [pw, if_neg (not_le.mpr e)]
  have i1 : IntervalIntegrable (fun x => (pw d Y₁ Y₂ x - 1) * w x) MeasureTheory.volume 0 d :=
    ((by fun_prop : Continuous fun x => (Y₁ x - 1) * w x).intervalIntegrable 0 d).congr
      (fun x hx => by
        rw [uIoc_of_le hd0] at hx
        simp only [pw, if_pos hx.2])
  have i2 : IntervalIntegrable (fun x => (pw d Y₁ Y₂ x - 1) * w x) MeasureTheory.volume d L :=
    ((by fun_prop : Continuous fun x => (Y₂ x - 1) * w x).intervalIntegrable d L).congr
      (fun x hx => by
        rw [uIoc_of_le hdL] at hx
        simp only [pw, if_neg (not_le.mpr hx.1)])
  rw [← integral_add_adjacent_intervals i1 i2, e1, e2]

/-! ## The arms and the moment solution at prescribed lengths

Fixed data: `a = |c|`, `s`, the length `L`. The paper's rate is `k = a/s`. -/

/-- The weight `e^{-kx}`. -/
def ee (a s x : ℝ) : ℝ := exp (-(a / s) * x)

/-- The first arm started at `0`: `X₀(x) = e^{-kx} ∫₀^x e^{kt} dt / s`. -/
def X0 (a s x : ℝ) : ℝ := exp (-(a / s) * x) * (∫ t in (0 : ℝ)..x, exp (a / s * t)) / s

/-- The first arm `X(x) = u e^{-kx} + X₀(x)`, the solution of `X' = r - kX`, `X(0) = u`. -/
def Xu (a s u x : ℝ) : ℝ := u * ee a s x + X0 a s x

/-- The part of the forcing `F₁ = k - (1 + X)/(2s)` before the cut that does not involve `u`. -/
def g₁ (a s x : ℝ) : ℝ := a / s - (1 + X0 a s x) / (2 * s)

/-- The response functional `∫₀^d q F₁ + ∫_d^L q F₂` of the forcing of `y = Y - 1`, with
`F₁ = k - (1 + X)/(2s)` (contact with the first tail) and `F₂ = k - r` (after the cut). -/
def Rsp (a s L : ℝ) (q : ℝ → ℝ) (d u : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..d, q x * g₁ a s x) - u / (2 * s) * (∫ x in (0 : ℝ)..d, q x * ee a s x) +
    ∫ x in d..L, q x * (a / s - 1 / s)

/-- The denominator `s D∗ = s - (1/(2s)) ∫₀^d K^k e^{-kt} dt` of Lemma 16.1.1. -/
def Mden (a s L d : ℝ) : ℝ := s - 1 / (2 * s) * ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x

/-- `D∗ = 1 - (r²/2) ∫₀^d K^k e^{-kt} dt` (Lemma 16.1.1). -/
def Dstar (a s L d : ℝ) : ℝ := 1 - 1 / (2 * s ^ 2) * ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x

/-- The initial value `u` of the first arm: the solution of the cosine moment (16.6),
`s u = -∫ K^k f∗`. -/
def uSol (a s L d : ℝ) : ℝ := -Rsp a s L (Kk (a / s) L) d 0 / Mden a s L d

/-- The initial value `v` of the reflected arm: `1 - v = ∫ W^k f∗` (the sine moment). -/
def vSol (a s L d : ℝ) : ℝ := 1 - Rsp a s L (Wk (a / s) L) d (uSol a s L d)

/-- The final value `V` of the reflected arm: `V - 1 = ∫ P^k f∗`. -/
def VSol (a s L d : ℝ) : ℝ := 1 + Rsp a s L (Pk (a / s) L) d (uSol a s L d)

/-- The first arm of the solution. -/
def Xs (a s L d x : ℝ) : ℝ := Xu a s (uSol a s L d) x

/-- The reflected arm before the cut: `Y₁' = kY₁ - r(1 + X)/2`, `Y₁(0) = v`. -/
def Y1 (a s L d x : ℝ) : ℝ :=
  exp (a / s * x) * (vSol a s L d -
    1 / (2 * s) * ∫ t in (0 : ℝ)..x, exp (-(a / s) * t) * (1 + Xs a s L d t))

/-- The reflected arm after the cut: `Y₂' = kY₂ - r`, `Y₂(d) = Y₁(d)`. -/
def Y2 (a s L d x : ℝ) : ℝ :=
  exp (a / s * x) * (vSol a s L d -
    1 / (2 * s) * (∫ t in (0 : ℝ)..d, exp (-(a / s) * t) * (1 + Xs a s L d t)) -
      1 / s * ∫ t in d..x, exp (-(a / s) * t))

/-! ### Calculus of the arms -/

theorem hasDerivAt_int0 {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_X0 {a s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (X0 a s) ((1 - a * X0 a s x) / s) x := by
  have h1 : HasDerivAt (fun x => exp (-(a / s) * x)) (exp (-(a / s) * x) * (-(a / s) * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  have h2 := hasDerivAt_int0 (f := fun t => exp (a / s * t)) (by fun_prop) x
  refine ((h1.mul h2).div_const s).congr_deriv ?_
  have e : exp (-(a / s) * x) * exp (a / s * x) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  simp only [X0]
  generalize exp (-(a / s) * x) = E1 at e ⊢
  generalize exp (a / s * x) = E2 at e ⊢
  field_simp
  linear_combination s * e

theorem continuous_X0 {a s : ℝ} (hs : s ≠ 0) : Continuous (X0 a s) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_X0 hs x).continuousAt

theorem continuous_ee (a s : ℝ) : Continuous (ee a s) := by unfold ee; fun_prop

theorem hasDerivAt_Xu {a s : ℝ} (hs : s ≠ 0) (u x : ℝ) :
    HasDerivAt (Xu a s u) ((1 - a * Xu a s u x) / s) x := by
  have h1 : HasDerivAt (fun x => exp (-(a / s) * x)) (exp (-(a / s) * x) * (-(a / s) * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  refine ((h1.const_mul u).add (hasDerivAt_X0 hs x)).congr_deriv ?_
  simp only [Xu, ee]
  field_simp
  ring

theorem continuous_Xu {a s : ℝ} (hs : s ≠ 0) (u : ℝ) : Continuous (Xu a s u) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Xu hs u x).continuousAt

theorem Xu_zero (a s u : ℝ) : Xu a s u 0 = u := by simp [Xu, ee, X0]

theorem X0_nonneg {a s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) : 0 ≤ X0 a s x := by
  unfold X0
  have : 0 ≤ ∫ t in (0 : ℝ)..x, exp (a / s * t) :=
    integral_nonneg hx fun t _ => (exp_pos _).le
  positivity

/-- The forcing identity: `∫₀^d q F₁ + ∫_d^L q F₂ = Rsp`. -/
theorem Rsp_eq {a s L d u : ℝ} (hs : s ≠ 0) {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ x in (0 : ℝ)..d, q x * (a / s - (1 + Xu a s u x) / (2 * s))) +
        ∫ x in d..L, q x * (a / s - 1 / s) = Rsp a s L q d u := by
  have hX := continuous_X0 (a := a) hs
  have hee := continuous_ee a s
  have e : ∀ x, q x * (a / s - (1 + Xu a s u x) / (2 * s)) =
      q x * g₁ a s x - u / (2 * s) * (q x * ee a s x) := by
    intro x; simp only [Xu, g₁]; ring
  simp_rw [e]
  rw [integral_sub ((by unfold g₁; fun_prop : Continuous fun x => q x * g₁ a s x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => q x * ee a s x).intervalIntegrable _ _ |>.const_mul _),
    integral_const_mul]
  rfl

theorem Rsp_sub (a s L : ℝ) (q : ℝ → ℝ) (d u : ℝ) :
    Rsp a s L q d u = Rsp a s L q d 0 - u / (2 * s) * ∫ x in (0 : ℝ)..d, q x * ee a s x := by
  simp only [Rsp]; ring

/-- The cosine moment in the closed form (16.6): `Rsp K = -s u`. -/
theorem Rsp_K_uSol {a s L d : ℝ} (hM : Mden a s L d ≠ 0) :
    Rsp a s L (Kk (a / s) L) d (uSol a s L d) = -(s * uSol a s L d) := by
  rw [Rsp_sub]
  have h : uSol a s L d * Mden a s L d = -Rsp a s L (Kk (a / s) L) d 0 := by
    unfold uSol; field_simp
  unfold Mden at h
  linear_combination h

theorem continuous_Xs {a s L d : ℝ} (hs : s ≠ 0) : Continuous (Xs a s L d) :=
  continuous_Xu hs _

theorem hasDerivAt_Y1 {a s L d : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (Y1 a s L d) ((a * Y1 a s L d x - (1 + Xs a s L d x) / 2) / s) x := by
  have hX := continuous_Xs (a := a) (L := L) (d := d) hs
  have h1 : HasDerivAt (fun x => exp (a / s * x)) (exp (a / s * x) * (a / s * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  have h2 := hasDerivAt_int0 (f := fun t => exp (-(a / s) * t) * (1 + Xs a s L d t))
    (by fun_prop) x
  refine (h1.mul ((h2.const_mul (1 / (2 * s))).const_sub (vSol a s L d))).congr_deriv ?_
  have e : exp (a / s * x) * exp (-(a / s) * x) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  simp only [Y1]
  generalize exp (-(a / s) * x) = E1 at e ⊢
  generalize exp (a / s * x) = E2 at e ⊢
  field_simp
  linear_combination (-(s * (1 + Xs a s L d x))) * e

theorem hasDerivAt_Y2 {a s L d : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (Y2 a s L d) ((a * Y2 a s L d x - 1) / s) x := by
  have h1 : HasDerivAt (fun x => exp (a / s * x)) (exp (a / s * x) * (a / s * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  have h2 : HasDerivAt (fun x => ∫ t in d..x, exp (-(a / s) * t)) (exp (-(a / s) * x)) x :=
    ((by fun_prop : Continuous fun t => exp (-(a / s) * t)).integral_hasStrictDerivAt d x).hasDerivAt
  refine (h1.mul ((h2.const_mul (1 / s)).const_sub _)).congr_deriv ?_
  have e : exp (a / s * x) * exp (-(a / s) * x) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  simp only [Y2]
  generalize exp (-(a / s) * x) = E1 at e ⊢
  generalize exp (a / s * x) = E2 at e ⊢
  field_simp
  linear_combination (-2 * s) * e

theorem Y1_zero (a s L d : ℝ) : Y1 a s L d 0 = vSol a s L d := by simp [Y1]

theorem junction_Y (a s L d : ℝ) : Y1 a s L d d = Y2 a s L d d := by simp [Y1, Y2]

/-- The arm equations for `y = Y - 1`: `y₁' = k y₁ + F₁`, `y₂' = k y₂ + F₂`. -/
theorem hasDerivAt_y1 {a s L d : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Y1 a s L d x - 1)
      (a / s * (Y1 a s L d x - 1) + (a / s - (1 + Xs a s L d x) / (2 * s))) x :=
  ((hasDerivAt_Y1 hs x).sub_const 1).congr_deriv (by field_simp; ring)

theorem hasDerivAt_y2 {a s L d : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Y2 a s L d x - 1) (a / s * (Y2 a s L d x - 1) + (a / s - 1 / s)) x :=
  ((hasDerivAt_Y2 hs x).sub_const 1).congr_deriv (by field_simp; ring)

/-- The three response identities at the solution: the sine moment vanishes, the cosine moment
is `s u`, and the final value is `V`. -/
theorem sol_moments {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0)
    (hS : Sk (a / s) L ≠ 0) :
    ((∫ x in (0 : ℝ)..d, (Y1 a s L d x - 1) * sin x) + ∫ x in d..L, (Y2 a s L d x - 1) * sin x)
        = 0 ∧
      ((∫ x in (0 : ℝ)..d, (Y1 a s L d x - 1) * cos x) +
          ∫ x in d..L, (Y2 a s L d x - 1) * cos x) = s * uSol a s L d ∧
      Y2 a s L d L = VSol a s L d := by
  have hX := continuous_Xs (a := a) (L := L) (d := d) hs
  have hF₁ : Continuous fun x => a / s - (1 + Xs a s L d x) / (2 * s) := by fun_prop
  have hF₂ : Continuous fun _ : ℝ => a / s - 1 / s := continuous_const
  have hK : Continuous (Kk (a / s) L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Kk _ L x).continuousAt
  have hW : Continuous (Wk (a / s) L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wk _ L x).continuousAt
  have hP : Continuous (Pk (a / s) L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Pk _ L x).continuousAt
  have iW := pw_identity (L := L) (α := 0) (β := -(1 / Sk (a / s) L)) (hasDerivAt_Wk (a / s) L)
    (fun x => by ring) (hasDerivAt_y1 (L := L) (d := d) hs) (hasDerivAt_y2 hs) hF₁ hF₂
    (by rw [junction_Y])
  have iK := pw_identity (L := L) (α := 1)
    (β := a / s - sin L * exp (a / s * L) / Sk (a / s) L) (hasDerivAt_Kk (a / s) L)
    (fun x => by ring) (hasDerivAt_y1 (L := L) (d := d) hs) (hasDerivAt_y2 hs) hF₁ hF₂
    (by rw [junction_Y])
  have iP := pw_identity (L := L) (α := 0) (β := exp (a / s * L) / Sk (a / s) L)
    (hasDerivAt_Pk (a / s) L)
    (fun x => by ring) (hasDerivAt_y1 (L := L) (d := d) hs) (hasDerivAt_y2 hs) hF₁ hF₂
    (by rw [junction_Y])
  simp only [Xs] at iW iK iP
  rw [Rsp_eq hs hW, Wk_self, Wk_zero _ hS, Y1_zero] at iW
  rw [Rsp_eq hs hK, Kk_self _ hS, Kk_zero, Rsp_K_uSol hM] at iK
  rw [Rsp_eq hs hP, Pk_self _ hS, Pk_zero] at iP
  have hv : vSol a s L d = 1 - Rsp a s L (Wk (a / s) L) d (uSol a s L d) := rfl
  have hV : VSol a s L d = 1 + Rsp a s L (Pk (a / s) L) d (uSol a s L d) := rfl
  have hsine : ((∫ x in (0 : ℝ)..d, (Y1 a s L d x - 1) * sin x) +
      ∫ x in d..L, (Y2 a s L d x - 1) * sin x) = 0 := by
    have h1 : -(1 / Sk (a / s) L) * ((∫ x in (0 : ℝ)..d, (Y1 a s L d x - 1) * sin x) +
        ∫ x in d..L, (Y2 a s L d x - 1) * sin x) = 0 := by
      rw [hv] at iW; linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (neg_eq_zero.mp h) (by simp [hS])
    · exact h
  refine ⟨hsine, ?_, ?_⟩
  · rw [hsine] at iK; linarith
  · rw [hsine] at iP; rw [hV]; linarith

/-! ### The standing hypotheses and the signs of the solution -/

theorem ee_pos (a s x : ℝ) : 0 < ee a s x := exp_pos _

theorem contKk (κ L : ℝ) : Continuous (Kk κ L) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Kk _ L x).continuousAt

theorem contWk (κ L : ℝ) : Continuous (Wk κ L) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wk _ L x).continuousAt

theorem contPk (κ L : ℝ) : Continuous (Pk κ L) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Pk _ L x).continuousAt

/-- The standing hypotheses of Section 16.2 in the variables `a = |c|`, `s`, `L`: `s² + a² = 1`,
`0 ≤ a < 7/20` and `0 < L ≤ 0.966`. (On `[π/2, θ₂]` with `L ≤ H_max = θ₂/2` these hold by
`AngledSofa.ThreePhaseMatch.neg_cos_lt_of_le_θ₂` and `AngledSofa.FiveSofa.le_966_of`.) -/
structure Prm (a s L : ℝ) : Prop where
  s_pos : 0 < s
  sa : s ^ 2 + a ^ 2 = 1
  a_nonneg : 0 ≤ a
  a_lt : a < 7 / 20
  L_pos : 0 < L
  L_le : L ≤ 0.966

namespace Prm

variable {a s L : ℝ} (h : Prm a s L)
include h

theorem s_ne : s ≠ 0 := h.s_pos.ne'

theorem s_ge : 0.93 ≤ s := by
  have := h.sa; have := h.a_lt; have := h.a_nonneg; have := h.s_pos
  nlinarith

theorem s_le : s ≤ 1 := by
  have := h.sa; have := h.s_pos; nlinarith [sq_nonneg a]

theorem s_sq_ge : 1 - (7 / 20) ^ 2 < s ^ 2 := by
  have := h.sa; have := h.a_lt; have := h.a_nonneg
  nlinarith

theorem L_lt_pi : L < π := by linarith [h.L_le, pi_gt_three]

theorem L_le_half_pi : L ≤ π / 2 := by linarith [h.L_le, pi_gt_three]

theorem k_nonneg : 0 ≤ a / s := div_nonneg h.a_nonneg h.s_pos.le

theorem Sk_ne : Sk (a / s) L ≠ 0 := (Sk_pos _ h.L_pos h.L_lt_pi.le).ne'

theorem Sk_pos' : 0 < Sk (a / s) L := Sk_pos _ h.L_pos h.L_lt_pi.le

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
theorem int_Kee_le {d : ℝ} (hd : d ∈ Icc 0 L) :
    ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x ≤ d ^ 2 / 2 := by
  have hc := contKk (a / s) L
  have := integral_mono_on (μ := MeasureTheory.volume) (f := fun x => Kk (a / s) L x * ee a s x)
    (g := fun x => x) hd.1
    ((hc.mul (continuous_ee a s)).intervalIntegrable 0 d) (continuous_id.intervalIntegrable 0 d)
    fun x hx => h.Kee_le ⟨hx.1, hx.2.trans hd.2⟩
  rw [integral_id] at this
  linarith

theorem int_Kee_nonneg {d : ℝ} (hd : d ∈ Icc 0 L) :
    0 ≤ ∫ x in (0 : ℝ)..d, Kk (a / s) L x * ee a s x :=
  integral_nonneg hd.1 fun x hx =>
    mul_nonneg (h.Kk_nonneg ⟨hx.1, hx.2.trans hd.2⟩) (ee_pos a s x).le

/-- `s D∗ > 0`; more precisely `2 s (s D∗) ≥ 2 s² - d²/2`. -/
theorem Mden_ge {d : ℝ} (hd : d ∈ Icc 0 L) : 2 * s ^ 2 - d ^ 2 / 2 ≤ 2 * s * Mden a s L d := by
  have := h.int_Kee_le hd
  have hs := h.s_pos
  unfold Mden
  field_simp
  linarith

theorem Mden_pos {d : ℝ} (hd : d ∈ Icc 0 L) : 0 < Mden a s L d := by
  have h1 := h.Mden_ge hd
  have := h.s_ge; have := h.s_pos
  have hd2 : d ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ hd.1 (hd.2.trans h.L_le) 2
  have : 0 < 2 * s * Mden a s L d := by nlinarith
  exact pos_of_mul_pos_right this (by positivity)

theorem int_K_pos : 0 < ∫ x in (0 : ℝ)..L, Kk (a / s) L x :=
  intervalIntegral_pos_of_pos_on ((contKk (a / s) L).intervalIntegrable _ _)
    (fun _ hx => Kk_pos _ h.L_pos h.L_lt_pi hx) h.L_pos

/-- The numerator of (16.6) is positive. -/
theorem num_pos {d : ℝ} (hd : d ∈ Icc 0 L) : 0 < -Rsp a s L (Kk (a / s) L) d 0 := by
  have hs := h.s_pos
  have hc := contKk (a / s) L
  have hX := continuous_X0 (a := a) h.s_ne
  set c := (1 - 2 * a) / (2 * s) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; have := h.a_lt; apply div_pos <;> linarith
  have e1 : c * ∫ x in (0 : ℝ)..d, Kk (a / s) L x ≤ -∫ x in (0 : ℝ)..d, Kk (a / s) L x * g₁ a s x := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_on hd.1 ((hc.const_mul _).intervalIntegrable _ _)
      ((by unfold g₁; fun_prop : Continuous fun x => -(Kk (a / s) L x * g₁ a s x)).intervalIntegrable _ _)
      fun x hx => ?_
    have hK := h.Kk_nonneg ⟨hx.1, hx.2.trans hd.2⟩
    have hX0 := X0_nonneg (a := a) hs hx.1
    have : c ≤ -g₁ a s x := by
      rw [hcdef]; unfold g₁
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    nlinarith
  have e2 : c * ∫ x in d..L, Kk (a / s) L x ≤ -∫ x in d..L, Kk (a / s) L x * (a / s - 1 / s) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_on hd.2 ((hc.const_mul _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => -(Kk (a / s) L x * (a / s - 1 / s))).intervalIntegrable _ _)
      fun x hx => ?_
    have hK := h.Kk_nonneg ⟨hd.1.trans hx.1, hx.2⟩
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

/-- **`u > 0`** (Lemma 16.1.1). -/
theorem uSol_pos {d : ℝ} (hd : d ∈ Icc 0 L) : 0 < uSol a s L d :=
  div_pos (h.num_pos hd) (h.Mden_pos hd)

theorem continuous_Y1 (d : ℝ) : Continuous (Y1 a s L d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Y1 h.s_ne x).continuousAt

theorem continuous_Y2 (d : ℝ) : Continuous (Y2 a s L d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Y2 h.s_ne x).continuousAt

/-- **Lemma 16.1.1, existence**: for `0 ≤ d ≤ L`, the arms built from `u = uSol`, `v = vSol`
solve the moment equations: they form a `MomentSetup`. -/
theorem setup {d : ℝ} (hd : d ∈ Icc 0 L) :
    MomentSetup a s L d (uSol a s L d) (Xs a s L d) (Y1 a s L d) (Y2 a s L d) := by
  obtain ⟨hsine, hcos, -⟩ := sol_moments (L := L) (d := d) h.s_ne (h.Mden_pos hd).ne' h.Sk_ne
  exact
    { s_pos := h.s_pos, sa := h.sa, a_nonneg := h.a_nonneg, a_lt := h.a_lt, L_pos := h.L_pos
      L_le := h.L_le, d_nonneg := hd.1, d_le := hd.2, u_pos := h.uSol_pos hd
      X_zero := Xu_zero _ _ _
      hX := fun x => hasDerivAt_Xu h.s_ne _ x
      hY₁ := fun x => hasDerivAt_Y1 h.s_ne x
      hY₂ := fun x => hasDerivAt_Y2 h.s_ne x
      junction := junction_Y _ _ _ _
      sine := by
        rw [pw_split hd.1 hd.2 (h.continuous_Y1 d) (h.continuous_Y2 d) continuous_sin
          (junction_Y _ _ _ _)]
        exact hsine
      cosine := by
        rw [pw_split hd.1 hd.2 (h.continuous_Y1 d) (h.continuous_Y2 d) continuous_cos
          (junction_Y _ _ _ _)]
        exact hcos }

/-- The final value of the reflected arm is `VSol`. -/
theorem final_eq {d : ℝ} (hd : d ∈ Icc 0 L) : pw d (Y1 a s L d) (Y2 a s L d) L = VSol a s L d := by
  rw [(h.setup hd).pw_of_ge hd.2]
  exact (sol_moments (L := L) (d := d) h.s_ne (h.Mden_pos hd).ne' h.Sk_ne).2.2

/-- **Lemma 16.1.1, uniqueness**: the moment equations determine `u` and `v`. If arms
`X, Y₁, Y₂` solve the arm equations, join at the cut `d` and satisfy the moment equations, then
`X(0) = uSol`, `Y₁(0) = vSol` and the final value is `VSol`. -/
theorem unique {d u : ℝ} (hd : d ∈ Icc 0 L) {X Y₁ Y₂ : ℝ → ℝ} (hX0 : X 0 = u)
    (hX : ∀ x, HasDerivAt X ((1 - a * X x) / s) x)
    (hY₁ : ∀ x, HasDerivAt Y₁ ((a * Y₁ x - (1 + X x) / 2) / s) x)
    (hY₂ : ∀ x, HasDerivAt Y₂ ((a * Y₂ x - 1) / s) x) (hj : Y₁ d = Y₂ d)
    (hsine : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x = 0)
    (hcos : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * cos x = s * u) :
    u = uSol a s L d ∧ Y₁ 0 = vSol a s L d ∧ pw d Y₁ Y₂ L = VSol a s L d := by
  have hs := h.s_ne
  -- the first arm is `Xu u`
  have hXe : X = Xu a s u := by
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
  subst hXe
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
    have hM := (h.Mden_pos hd).ne'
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

end Prm

end AngledSofa.Paper.L1622
