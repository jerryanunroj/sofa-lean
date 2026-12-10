import SofaProof.Paper.Ch18L1841
import SofaProof.Paper.Ch18_P1851
import SofaProof.Obtuse.PartialII.Thm1852

/-!
# Proposition 18.5.1(e): stationarity of `Q_ϰ` at `d*`

For `π/2 < θ < π`, `0 < ε < γ` and `ϰ = γ − ε`, the functional `Q_ϰ` on data `d = (a, b)` is the
formula `QdK θ ε a b = J(Γ_d)` (Section 18.4) for `C²` data, and its extension `EK θ ϰ a b`
(Lemma 18.4.1) for Lipschitz data. Both are formulas in the data, defined without any cap.

* `eK_identity`: for every Lipschitz `d = (a, b)` on `[0, ϰ]` with `a(ϰ) = ½ cos ε` and
  `b(0) = ½` (the endpoint conditions of `H₁^ϰ`),
  `Q_ϰ(d) = Q*_II(θ, ε) + Ψ_ϰ(y_d − y_{d*})`, where `y_d − y_{d*} = q_d − q*` (`etaD1`, `etaD2`).
  This is the identity in the proof of Theorem 18.5.2 ("For any `d ∈ H₁^ϰ` ...
  `Q_ϰ(d) = Q*_II + Ψ_ϰ(y_L)`"), proved here directly on the data, by the same potential as
  `qK_identity`.
* `etaD_stat`: for the stationary data `d* = (a*, b*)` of Proposition 18.5.1(d), `q_{d*} = q*`.
* `eK_line`: hence `Q_ϰ(d* + s L) = Q*_II(θ, ε) + s² Ψ_ϰ(y_L)` for every Lipschitz `L = (a, b)` with
  `a(ϰ) = b(0) = 0` (`L ∈ H₀^ϰ`).
* `prop1851e`: **Proposition 18.5.1(e)**, `DQ_ϰ(d*)[L] = 0` for every `L ∈ H₀^ϰ`, stated as
  `HasDerivAt (fun s => Q_ϰ(d* + s L)) 0 0`, for `QdK` and `C²` variations and for `EK` and
  Lipschitz variations; also `Q_ϰ(d*) = Q*_II(θ, ε)` (Proposition 18.5.1(f)).
-/

noncomputable section

namespace AngledSofa.Obtuse.P1851e

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral Filter Topology
open AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ AngledSofa.Obtuse.Concavity
open AngledSofa.Obtuse.Identity AngledSofa.Paper.L184
open scoped RealInnerProductSpace

/-- First coordinate of `y_d − y_{d*} = q_d − q*` for data `d = (a, b)`. -/
def etaD1 (θ ε : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := qd1 θ a b t - qsx θ ε t

/-- Second coordinate of `y_d − y_{d*} = q_d − q*`. -/
def etaD2 (θ ε : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := qd2 θ a b t - qsy θ ε t

theorem a_eq_yL {θ : ℝ} (hs : sin θ ≠ 0) (a b : ℝ → ℝ) (t : ℝ) :
    a t = sin (θ + t) * yL1 θ a b t - cos (θ + t) * yL2 θ a b t := by
  have e : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
    rw [← sin_sub]; ring_nf
  unfold yL1 yL2
  field_simp
  linear_combination (-(a t)) * e

theorem b_eq_yL {θ : ℝ} (hs : sin θ ≠ 0) (a b : ℝ → ℝ) (t : ℝ) :
    b t = sin t * yL1 θ a b t - cos t * yL2 θ a b t := by
  have e : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
    rw [← sin_sub]; ring_nf
  unfold yL1 yL2
  field_simp
  linear_combination (-(b t)) * e

theorem lipI_yL1 {θ L : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (yL1 θ a b) := by
  have : yL1 θ a b = fun t => (sin θ)⁻¹ * (a t * cos t - b t * cos (θ + t)) := by
    funext t; unfold yL1; ring
  rw [this]
  exact ((la.mul (LipI.of_contDiff (by fun_prop))).sub
    (lb.mul (LipI.of_contDiff (f := fun t => cos (θ + t)) (by fun_prop)))).const_mul _

theorem lipI_yL2 {θ L : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (yL2 θ a b) := by
  have : yL2 θ a b = fun t => (sin θ)⁻¹ * (a t * sin t - b t * sin (θ + t)) := by
    funext t; unfold yL2; ring
  rw [this]
  exact ((la.mul (LipI.of_contDiff (by fun_prop))).sub
    (lb.mul (LipI.of_contDiff (f := fun t => sin (θ + t)) (by fun_prop)))).const_mul _

theorem lipI_qd1 {θ L : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (qd1 θ a b) := by
  have : qd1 θ a b = fun t => yL1 θ a b t - (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) := rfl
  rw [this]
  exact (lipI_yL1 la lb).sub
    (LipI.of_contDiff (f := fun t => (1 + cos θ)⁻¹ * (sin (θ + t) + sin t)) (by fun_prop))

theorem lipI_qd2 {θ L : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (qd2 θ a b) := by
  have : qd2 θ a b = fun t => yL2 θ a b t - (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t) := rfl
  rw [this]
  exact (lipI_yL2 la lb).sub
    (LipI.of_contDiff (f := fun t => (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t)) (by fun_prop))

/-- The tip of the data lies on `{e₁(0) · z = a(0)}`. -/
theorem tV_e1 {θ κ : ℝ} (hs : sin (κ - θ) ≠ 0) (a b : ℝ → ℝ) :
    tV0 θ κ a b * sin θ - tV1 θ κ a b * cos θ = a 0 := by
  unfold tV0 tV1
  rw [sin_sub] at hs ⊢
  have hs2 : cos θ * sin κ - cos κ * sin θ ≠ 0 := by contrapose! hs; linarith
  field_simp
  ring

/-- The tip of the data lies on `{e₂(ϰ) · z = b(ϰ)}`. -/
theorem tV_e2 {θ κ : ℝ} (hs : sin (κ - θ) ≠ 0) (a b : ℝ → ℝ) :
    tV0 θ κ a b * sin κ - tV1 θ κ a b * cos κ = b κ := by
  unfold tV0 tV1
  rw [sin_sub] at hs ⊢
  have hs2 : cos θ * sin κ - cos κ * sin θ ≠ 0 := by contrapose! hs; linarith
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- **The identity `Q_ϰ(d) = Q*_II(θ, ε) + Ψ_ϰ(y_d − y_{d*})` on data** (proof of Theorem 18.5.2):
for `π/2 < θ < π`, `0 < ε < γ`, `ϰ = γ − ε` and Lipschitz data `d = (a, b)` on `[0, ϰ]` with
`a(ϰ) = ½ cos ε` and `b(0) = ½`, the extension `EK` of `Q_ϰ` (Lemma 18.4.1) satisfies
`EK(d) = Q*_II(θ, ε) + Ψ_ϰ(η)` with `η = q_d − q* = y_d − y_{d*}`, and `η ∈ 𝒴_ϰ`. -/
theorem eK_identity {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {a b : ℝ → ℝ} (la : LipI (π - θ - ε) a) (lb : LipI (π - θ - ε) b)
    (hnorm : a (π - θ - ε) = 1 / 2 * cos ε) (hb0 : b 0 = 1 / 2) :
    EK θ (π - θ - ε) a b = QstarII θ ε + PsiK θ ε (etaD1 θ ε a b) (etaD2 θ ε a b) ∧
      LipI (π - θ - ε) (etaD1 θ ε a b) ∧ LipI (π - θ - ε) (etaD2 θ ε a b) ∧
      etaD2 θ ε a b 0 = 0 ∧
      sin ε * etaD1 θ ε a b (π - θ - ε) + cos ε * etaD2 θ ε a b (π - θ - ε) = 0 := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hs := Crossings.sinθ_pos h0 h1
  have hs' := hs.ne'
  have hp : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have hkk : (1 + cos θ)⁻¹ = (1 - cos θ) * (sin θ)⁻¹ ^ 2 := by
    have e2 : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by nlinarith [sin_sq_add_cos_sq θ]
    have hm : 1 - cos θ ≠ 0 := by linarith [SupportII.cos_neg' h0 h1]
    rw [inv_pow, e2, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  have h2c : 2 + cos θ ≠ 0 := (Teardrop.two_add_cos_pos θ).ne'
  obtain ⟨t1, t2, t3, t4⟩ := kappa_trig (θ := θ) ε
  have hqxk := qsx_kappa ε h0 h1 hε0.le hε1
  have hqyk := qsy_kappa ε h0 h1 hε0.le hε1
  have hrAk := rhoAK_kappa_eq ε h0 h1 hε0.le hε1
  have hrC0 := rhoCK_zero (θ := θ) ε
  have hrCk := rhoCK_kappa (θ := θ) ε
  have hQs := QstarII_eq_integral ε h
  have hch := cos_half_pos ε h0 h1 hε0.le hε1
  have hsg := sin_gbar_pos ε h0 h1 hε0.le hε1
  have hcg : 0 < cos (gbarII θ ε) :=
    cos_pos_of_mem_Ioo ⟨by unfold gbarII; linarith, by unfold gbarII; linarith⟩
  have hce : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this
    linear_combination this + sin_sq_add_cos_sq (ε / 2)
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this; exact this
  have hcg' : cos (gbarII θ ε) = sin θ * sin (ε / 2) - cos θ * cos (ε / 2) := by
    rw [cos_gbarII]; ring
  have hich : (cos (ε / 2))⁻¹ * cos (ε / 2) = 1 := inv_mul_cancel₀ hch.ne'
  have hhc := cos_sq_add_sin_sq (ε / 2)
  have hsc := cos_sq_add_sin_sq θ
  have hiv : (sin θ)⁻¹ * sin θ = 1 := inv_mul_cancel₀ hs'
  have hdet : sin (π - θ - ε - θ) ≠ 0 := by
    rw [show π - θ - ε - θ = -(θ - (π - θ - ε)) by ring, sin_neg]
    exact neg_ne_zero.2 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  obtain ⟨κ, hκ⟩ : ∃ κ, π - θ - ε = κ := ⟨_, rfl⟩
  rw [hκ] at la lb hnorm t1 t2 t3 t4 hqxk hqyk hrAk hrC0 hrCk hQs hdet
  rw [hκ]
  have hκ0 : 0 < κ := by linarith
  set n1 := etaD1 θ ε a b with hn1def
  set n2 := etaD2 θ ε a b with hn2def
  set k := (1 + cos θ)⁻¹ with hkdef
  have e0 : ∀ t, yL1 θ a b t = qsx θ ε t + k * (sin (θ + t) + sin t) + n1 t := fun t => by
    simp only [n1, etaD1, qd1]; ring
  have e1 : ∀ t, yL2 θ a b t = qsy θ ε t + k * (-cos (θ + t) - cos t) + n2 t := fun t => by
    simp only [n2, etaD2, qd2]; ring
  -- Lipschitz data on `[0, ϰ]`
  have cA := continuous_rhoAK (θ := θ) ε
  have cC := continuous_rhoCK (θ := θ) ε
  have lqx : LipI κ (qsx θ ε) := LipI.of_hasDerivAt (hasDerivAt_qsx ε h) (by fun_prop)
  have lqy : LipI κ (qsy θ ε) := LipI.of_hasDerivAt (hasDerivAt_qsy ε h) (by fun_prop)
  have lrA : LipI κ (rhoAK θ ε) := LipI.of_hasDerivAt (hasDerivAt_rhoAK ε h) (by fun_prop)
  have lrC : LipI κ (rhoCK θ ε) := LipI.of_hasDerivAt (hasDerivAt_rhoCK ε h) (by fun_prop)
  have lq0 : LipI κ (qd1 θ a b) := lipI_qd1 la lb
  have lq1 : LipI κ (qd2 θ a b) := lipI_qd2 la lb
  have l1 : LipI κ n1 := lq0.sub lqx
  have l2 : LipI κ n2 := lq1.sub lqy
  -- `η₂(0) = 0`
  have hn20 : n2 0 = 0 := by
    simp only [n2, etaD2, qd2, yL2, qsy_zero, hb0, add_zero, sin_zero, cos_zero, mul_zero,
      zero_sub]
    field_simp
    ring
  -- the six integrands
  have b1 : BM κ fun t => a t ^ 2 - deriv a t ^ 2 :=
    ((BM.of_lip la).pow 2).sub ((BM.deriv la).pow 2)
  have b2 : BM κ fun t => b t ^ 2 - deriv b t ^ 2 :=
    ((BM.of_lip lb).pow 2).sub ((BM.deriv lb).pow 2)
  have b3 : BM κ fun t => qd1 θ a b t * deriv (qd2 θ a b) t :=
    (BM.of_lip lq0).mul (BM.deriv lq1)
  have b4 : BM κ fun t => 1 / 2 * (rhoAK θ ε t + rhoCK θ ε t) := BM.of_continuous (by fun_prop)
  have b5 : BM κ fun t => n1 t * deriv n2 t - n2 t * deriv n1 t :=
    ((BM.of_lip l1).mul (BM.deriv l2)).sub ((BM.of_lip l2).mul (BM.deriv l1))
  have cS1 : BM κ fun t => sin (θ + t) := BM.of_continuous (by fun_prop)
  have cC1 : BM κ fun t => cos (θ + t) := BM.of_continuous (by fun_prop)
  have cS : BM κ fun t => sin t := BM.of_continuous (by fun_prop)
  have cC : BM κ fun t => cos t := BM.of_continuous (by fun_prop)
  have b6 : BM κ fun t => (deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
      (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2 :=
    ((((BM.deriv l1).mul cS1).sub ((BM.deriv l2).mul cC1)).pow 2).add
      ((((BM.deriv l1).mul cS).sub ((BM.deriv l2).mul cC)).pow 2)
  have hlin := integral_six hκ0.le b1 b2 b3 b4 b5 b6
  -- the potential is Lipschitz
  have lB' : LipI κ (PartialQ.Bfun θ ε n1 n2) := by
    have := lipI_Bfull (s := sin θ) (c := cos θ)
      (((LipI.of_contDiff (f := fun t => sin (θ + t)) (by fun_prop)).mul lqx).sub
        ((LipI.of_contDiff (f := fun t => cos (θ + t)) (by fun_prop)).mul lqy))
      (((LipI.of_contDiff (f := fun t => cos (θ + t)) (by fun_prop)).mul lqx).add
        ((LipI.of_contDiff (f := fun t => sin (θ + t)) (by fun_prop)).mul lqy))
      (((LipI.of_contDiff (f := fun t => sin (θ + t)) (by fun_prop)).mul l1).sub
        ((LipI.of_contDiff (f := fun t => cos (θ + t)) (by fun_prop)).mul l2))
      (((LipI.of_contDiff (f := fun t => cos (θ + t)) (by fun_prop)).mul l1).add
        ((LipI.of_contDiff (f := fun t => sin (θ + t)) (by fun_prop)).mul l2))
      lrA lrC (lqx.add l1) (lqy.add l2)
    exact this
  -- the integrand is the derivative of `B`
  have hE : ∫ t in (0 : ℝ)..κ,
      ((1 / 2) * (a t ^ 2 - deriv a t ^ 2) +
        (1 / 2) * (b t ^ 2 - deriv b t ^ 2) +
        qd1 θ a b t * deriv (qd2 θ a b) t - 1 / 2 * (rhoAK θ ε t + rhoCK θ ε t) -
        (3 / 2) * (n1 t * deriv n2 t - n2 t * deriv n1 t) +
        (1 / 2) * ((deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
          (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2)) =
      PartialQ.Bfun θ ε n1 n2 κ - PartialQ.Bfun θ ε n1 n2 0 := by
    refine Concavity.ftc hκ0.le lB' ?_
    filter_upwards [l1.ae_diff hκ0.le, l2.ae_diff hκ0.le] with t d1 d2 ht
    have hn1 := (d1 ht).hasDerivAt
    have hn2 := (d2 ht).hasDerivAt
    have hqx := hasDerivAt_qsx ε h t
    have hqy := hasDerivAt_qsy ε h t
    have hS1 := hasDerivAt_sin_add θ t
    have hC1 := hasDerivAt_cos_add θ t
    have H := hasDerivAt_Bfull (s := sin θ) (c := cos θ) ((hS1.mul hqx).sub (hC1.mul hqy))
      ((hC1.mul hqx).add (hS1.mul hqy)) ((hS1.mul hn1).sub (hC1.mul hn2))
      ((hC1.mul hn1).add (hS1.mul hn2)) (hasDerivAt_rhoAK ε h t) (hasDerivAt_rhoCK ε h t)
      (hqx.add hn1) (hqy.add hn2)
    refine H.congr_deriv ?_
    have hY0 : HasDerivAt (fun t => yL1 θ a b t)
        ((-(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t) +
          k * (cos (θ + t) + cos t) + deriv n1 t) t :=
      ((hqx.add ((hS1.add (hasDerivAt_sin t)).const_mul k)).add hn1).congr_of_eventuallyEq
        (Eventually.of_forall fun x => e0 x)
    have hY1 : HasDerivAt (fun t => yL2 θ a b t)
        ((-(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t) +
          k * (sin (θ + t) + sin t) + deriv n2 t) t := by
      have := (hqy.add (((hC1.neg).sub (hasDerivAt_cos t)).const_mul k)).add hn2
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => e1 x)).congr_deriv ?_
      ring
    have hA := (hS1.mul hY0).sub (hC1.mul hY1)
    have hB := ((hasDerivAt_sin t).mul hY0).sub ((hasDerivAt_cos t).mul hY1)
    have hQ1 : HasDerivAt (qd2 θ a b)
        ((-(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t) + deriv n2 t) t :=
      (hqy.add hn2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        show qd2 θ a b x = qsy θ ε x + n2 x
        simp only [n2, etaD2]; ring)
    refine (core (s := sin θ) (c := cos θ) (iv := (sin θ)⁻¹) (k := k) (S := sin t) (C := cos t)
      (S1 := sin (θ + t)) (C1 := cos (θ + t)) (qx := qsx θ ε t) (qy := qsy θ ε t)
      (rA := rhoAK θ ε t) (rC := rhoCK θ ε t) (n1 := n1 t) (n2 := n2 t) (n1d := deriv n1 t)
      (n2d := deriv n2 t) (qxd := -(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t)
      (qyd := -(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t)
      ?_ ?_ ?_ ?_ ?_ ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by ring) (by ring) (by ring)
      (by ring) (div_eq_mul_inv _ _) (div_eq_mul_inv _ _) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (sin_add θ t) (cos_add θ t) hkk hiv hsc
      (cos_sq_add_sin_sq t)).symm
    · rw [a_eq_yL hs' a b, e0, e1]
    · rw [show a = _ from funext (a_eq_yL hs' a b)]
      refine hA.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [b_eq_yL hs' a b, e0, e1]
    · rw [show b = _ from funext (b_eq_yL hs' a b)]
      refine hB.deriv.trans ?_
      rw [e0, e1]; ring
    · show qd1 θ a b t = qsx θ ε t + n1 t
      simp only [n1, etaD1]; ring
    · exact hQ1.deriv
  -- the endpoint values
  set sh := sin (ε / 2)
  set ch := cos (ε / 2)
  set ich := (cos (ε / 2))⁻¹
  set ell := ellII θ ε
  set x0 := n1 0
  set x1 := n1 κ * (ch ^ 2 - sh ^ 2) - n2 κ * (2 * sh * ch) with hx1
  have hnorm' : a κ = 1 / 2 * (ch ^ 2 - sh ^ 2) := by rw [hnorm, hce]
  have hqx' : qsx θ ε κ = -(sh * ich) - ell * (ch ^ 2 - sh ^ 2) := by
    rw [hqxk, tan_eq_sin_div_cos, hce, div_eq_mul_inv]
  have hqy' : qsy θ ε κ = -(1 / 2) + ell * (2 * sh * ch) := by rw [hqyk, hse]
  have hUk := alg_Uk t1 t2 hqx' hqy' hich hhc
  have hWk := alg_Wk t1 t2 hqx' hqy' hich hhc
  have haκ : a κ = sin (θ + κ) * (qsx θ ε κ + k * (sin (θ + κ) + sin κ) + n1 κ) -
      cos (θ + κ) * (qsy θ ε κ + k * (-cos (θ + κ) - cos κ) + n2 κ) := by
    rw [a_eq_yL hs' a b, e0, e1]
  have hNk := alg_Nk haκ t1 t2 t3 t4 hqx' hqy' hkk hnorm' hiv hich hsc hhc
  have hMk := alg_Mk hx1 t1 t2
  have hQxk := alg_Qxk hx1 t1 t2 hqx' hNk hhc
  have hQyk := alg_Qyk hx1 t1 t2 hqy' hNk hhc
  have ha0 : a 0 = sin θ * (-ell + k * (sin θ + 0) + x0) -
      cos θ * (1 / 2 + k * (-cos θ - 1) + 0) := by
    rw [a_eq_yL hs' a b, e0, e1, hn20, qsx_zero, qsy_zero]
    simp only [add_zero, sin_zero, cos_zero]
    rfl
  have ha0' := alg_a0 ha0 hkk hiv hsc
  have hbκ : b κ = sin κ * (qsx θ ε κ + k * (sin (θ + κ) + sin κ) + n1 κ) -
      cos κ * (qsy θ ε κ + k * (-cos (θ + κ) - cos κ) + n2 κ) := by
    rw [b_eq_yL hs' a b, e0, e1]
  have hbk := alg_bk hbκ haκ hx1 t1 t2 t3 t4 hqx' hqy' hkk hnorm' hiv hich hhc
  rw [← hkk] at hbk
  -- the tip
  have hV1 := tV_e1 (θ := θ) (κ := κ) hdet a b
  have hV2 := tV_e2 (θ := θ) (κ := κ) hdet a b
  set V0 := tV0 θ κ a b
  set V1 := tV1 θ κ a b
  have hisg : (sin (gbarII θ ε))⁻¹ * sin (gbarII θ ε) = 1 := inv_mul_cancel₀ hsg.ne'
  have hicg : (cos (gbarII θ ε))⁻¹ * cos (gbarII θ ε) = 1 := inv_mul_cancel₀ hcg.ne'
  have hb2 := alg_b2 (b2 := V0 * cos κ + V1 * sin κ) (b1 := V0 * cos θ + V1 * sin θ) rfl
    hV1.symm rfl t3 t4 (sin_gbarII (θ := θ) (ε := ε)) hcg' hsc
  have hb1 := alg_b1 (b1 := V0 * cos θ + V1 * sin θ) rfl hV1.symm hV2.symm t3 t4 hisg hicg
    (sin_gbarII (θ := θ) (ε := ε)) hcg' hsc
  have hell : ell = (sh * ich + sin θ * rhoAK θ ε 0) / 2 := by
    show ellII θ ε = (sin (ε / 2) * (cos (ε / 2))⁻¹ + sin θ * rhoAK θ ε 0) / 2
    rw [ellII, rhoAK_zero, tan_eq_sin_div_cos]
    ring
  have hr0 : 1 / (2 + cos θ) * (2 + cos θ) = 1 := one_div_mul_cancel h2c
  have hbd := boundary hb2 hb1 ha0' hbk hell hrAk hkk hiv hisg hicg hich hr0
    (sin_gbarII (θ := θ) (ε := ε)) hcg' rfl hsc hhc
  -- the potential at the endpoints
  have eBk : PartialQ.Bfun θ ε n1 n2 κ = Bfull (sin θ) (cos θ) ((ch ^ 2 - sh ^ 2) / 2 - 1)
      (ell - sh ^ 3 * ich) 0 (-x1) (rhoAK θ ε κ) (rhoAK θ ε 0)
      (-(sh * ich) - ell * (ch ^ 2 - sh ^ 2) + x1 * (ch ^ 2 - sh ^ 2))
      (-(1 / 2) + ell * (2 * sh * ch) - x1 * (2 * sh * ch)) := by
    unfold PartialQ.Bfun
    rw [hUk, hWk, hNk, hMk, hrCk, hQxk, hQyk]
  have eB0 : PartialQ.Bfun θ ε n1 n2 0 = Bfull (sin θ) (cos θ) (-(sin θ * ell) - cos θ / 2)
      (-(cos θ * ell) + sin θ / 2) (sin θ * x0) (cos θ * x0) (rhoAK θ ε 0) (rhoAK θ ε κ)
      (-ell + x0) (1 / 2) := by
    have u0 : sin (θ + 0) * qsx θ ε 0 - cos (θ + 0) * qsy θ ε 0 = -(sin θ * ell) - cos θ / 2 := by
      rw [add_zero, qsx_zero, qsy_zero]; ring
    have w0 : cos (θ + 0) * qsx θ ε 0 + sin (θ + 0) * qsy θ ε 0 = -(cos θ * ell) + sin θ / 2 := by
      rw [add_zero, qsx_zero, qsy_zero]; ring
    have m0 : sin (θ + 0) * n1 0 - cos (θ + 0) * n2 0 = sin θ * x0 := by
      rw [add_zero, hn20]; ring
    have m1 : cos (θ + 0) * n1 0 + sin (θ + 0) * n2 0 = cos θ * x0 := by
      rw [add_zero, hn20]; ring
    have q0 : qsx θ ε 0 + n1 0 = -ell + x0 := by rw [qsx_zero]
    have q1 : qsy θ ε 0 + n2 0 = 1 / 2 := by rw [qsy_zero, hn20, add_zero]
    unfold PartialQ.Bfun
    rw [u0, w0, m0, m1, hrC0, q0, q1]
  -- the vertices, the slide and the tip cost
  have hP0 : PpK θ κ a = 0 := by
    unfold PpK
    rw [hnorm', t2]; ring
  have hPm : PmK θ κ a = -(sh * ich) := by
    unfold PmK
    have hsh : 0 < sh := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hnorm', t2, t1, div_eq_iff (by positivity)]
    linear_combination hhc + 2 * sh ^ 2 * hich
  have hq0k : qd1 θ a b κ = -(sh * ich) - ell * (ch ^ 2 - sh ^ 2) + x1 * (ch ^ 2 - sh ^ 2) := by
    have : qd1 θ a b κ = qsx θ ε κ + n1 κ := by simp only [n1, etaD1]; ring
    rw [this, ← hQxk]
  have hq1k : qd2 θ a b κ = -(1 / 2) + ell * (2 * sh * ch) - x1 * (2 * sh * ch) := by
    have : qd2 θ a b κ = qsy θ ε κ + n2 κ := by simp only [n2, etaD2]; ring
    rw [this, ← hQyk]
  have hT : tipCost θ ε (n1 0) (n1 κ * cos ε - n2 κ * sin ε) = sin θ / 4 *
      (ch * (cos (gbarII θ ε))⁻¹ * (x1 - x0) ^ 2 - sh * (sin (gbarII θ ε))⁻¹ * (x1 + x0) ^ 2) := by
    rw [tipCost, hce, hse]; ring
  have hI4 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := κ) (1 / 2 : ℝ)
    (fun t => rhoAK θ ε t + rhoCK θ ε t)
  refine ⟨?_, l1, l2, hn20, ?_⟩
  · rw [EK, hP0, hPm, hq0k, hq1k, hQs, PsiK, hκ, hT, hnorm', t1]
    linear_combination hbd + hI4 - hlin + hE + eBk - eB0
  · rw [hse, hce]
    rw [t1, t2] at hNk
    linear_combination hNk

/-! ## The stationary data and the line `d* + s L` -/

section Stat

open AngledSofa.Obtuse.Attain AngledSofa.Obtuse.P1851

variable {θ ε : ℝ}

/-- `Ψ_ϰ` is a quadratic form: `Ψ_ϰ(s y) = s² Ψ_ϰ(y)`. -/
theorem psiK_smul (s : ℝ) (f g : ℝ → ℝ) :
    PsiK θ ε (fun t => s * f t) (fun t => s * g t) = s ^ 2 * PsiK θ ε f g := by
  unfold PsiK tipCost
  simp only [deriv_const_mul_field']
  have I1 : ∫ t in (0 : ℝ)..(π - θ - ε), (s * f t * (s * deriv g t) - s * g t * (s * deriv f t)) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ - ε), (f t * deriv g t - g t * deriv f t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  have I2 : ∫ t in (0 : ℝ)..(π - θ - ε), ((s * deriv f t * sin (θ + t) -
        s * deriv g t * cos (θ + t)) ^ 2 + (s * deriv f t * sin t - s * deriv g t * cos t) ^ 2) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ - ε), ((deriv f t * sin (θ + t) -
        deriv g t * cos (θ + t)) ^ 2 + (deriv f t * sin t - deriv g t * cos t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [I1, I2]
  ring

variable (h : Std θ ε)
include h

theorem aS_coord (t : ℝ) :
    aS θ ε t = qsx θ ε t * sin (θ + t) - qsy θ ε t * cos (θ + t) + 1 := by
  rw [aS_eq_q h, curveQ_eq h, inner_e1']; simp [vecQ]

theorem bS_coord (t : ℝ) : bS θ ε t = qsx θ ε t * sin t - qsy θ ε t * cos t + 1 := by
  rw [bS_eq_q h, curveQ_eq h, inner_e2']; simp [vecQ]

/-- The inner corner of the stationary data is `q*`: `y_{d*} − w = q*`. -/
theorem etaD_stat (t : ℝ) :
    etaD1 θ ε (aS θ ε) (bS θ ε) t = 0 ∧ etaD2 θ ε (aS θ ε) (bS θ ε) t = 0 := by
  have hs : sin θ ≠ 0 := h.sin_pos.ne'
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos (by linarith [pi_pos, h.h0]) h.h1).ne'
  have hk : (1 + cos θ)⁻¹ * (1 + cos θ) = 1 := inv_mul_cancel₀ hc
  have ea := a_eq_yL hs (aS θ ε) (bS θ ε) t
  have eb := b_eq_yL hs (aS θ ε) (bS θ ε) t
  have qa := aS_coord h t
  have qb := bS_coord h t
  have c1 : cos θ = cos (θ + t) * cos t + sin (θ + t) * sin t := by rw [← cos_sub]; ring_nf
  have s1 : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by rw [← sin_sub]; ring_nf
  have p1 := sin_sq_add_cos_sq (θ + t)
  have p2 := sin_sq_add_cos_sq t
  set k := (1 + cos θ)⁻¹
  set X := etaD1 θ ε (aS θ ε) (bS θ ε) t with hX
  set Y := etaD2 θ ε (aS θ ε) (bS θ ε) t with hY
  have hX' : X = yL1 θ (aS θ ε) (bS θ ε) t - k * (sin (θ + t) + sin t) - qsx θ ε t := rfl
  have hY' : Y = yL2 θ (aS θ ε) (bS θ ε) t - k * (-cos (θ + t) - cos t) - qsy θ ε t := rfl
  have E1 : sin (θ + t) * X - cos (θ + t) * Y = 0 := by
    rw [hX', hY']
    linear_combination (-1 : ℝ) * ea + qa - k * p1 + k * c1 - hk
  have E2 : sin t * X - cos t * Y = 0 := by
    rw [hX', hY']
    linear_combination (-1 : ℝ) * eb + qb - k * p2 + k * c1 - hk
  have hX0 : X * sin θ = 0 := by
    rw [s1]; linear_combination cos t * E1 - cos (θ + t) * E2
  have hY0 : Y * sin θ = 0 := by
    rw [s1]; linear_combination sin t * E1 - sin (θ + t) * E2
  exact ⟨(mul_eq_zero.1 hX0).resolve_right hs, (mul_eq_zero.1 hY0).resolve_right hs⟩

theorem lipI_aS : LipI (π - θ - ε) (aS θ ε) :=
  LipI.of_contDiff ((contDiff_aS h).of_le (by norm_num))

theorem lipI_bS : LipI (π - θ - ε) (bS θ ε) :=
  LipI.of_contDiff ((contDiff_bS h).of_le (by norm_num))

theorem aS_kap : aS θ ε (π - θ - ε) = 1 / 2 * cos ε := (prop1851d h).2.2.1

theorem bS_zero : bS θ ε 0 = 1 / 2 := (prop1851d h).2.2.2.1

/-- Along the line `d* + s L`, `L ∈ H₀^ϰ`: `Q_ϰ(d* + s L) = Q*_II(θ, ε) + s² Ψ_ϰ(y_L)`, with
`y_L = (a v₂ − b v₁)/s` the corner of `L = (a, b)`. -/
theorem eK_line {La Lb : ℝ → ℝ} (lLa : LipI (π - θ - ε) La) (lLb : LipI (π - θ - ε) Lb)
    (hLa : La (π - θ - ε) = 0) (hLb : Lb 0 = 0) (s : ℝ) :
    EK θ (π - θ - ε) (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
      QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb) := by
  have hid := (eK_identity h.h0 h.h1 h.hε0 h.hε1 ((lipI_aS h).add (lLa.const_mul s))
    ((lipI_bS h).add (lLb.const_mul s)) (by simp only [hLa, mul_zero, add_zero]; exact aS_kap h)
    (by simp only [hLb, mul_zero, add_zero]; exact bS_zero h)).1
  have e1 : etaD1 θ ε (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
      fun t => s * yL1 θ La Lb t := by
    funext t
    have := (etaD_stat h t).1
    simp only [etaD1, qd1, yL1] at this ⊢
    linear_combination this
  have e2 : etaD2 θ ε (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
      fun t => s * yL2 θ La Lb t := by
    funext t
    have := (etaD_stat h t).2
    simp only [etaD2, qd2, yL2] at this ⊢
    linear_combination this
  rw [hid, e1, e2, psiK_smul]

/-- `Q_ϰ(d*) = Q*_II(θ, ε)` (Proposition 18.5.1(f)), for both forms of `Q_ϰ`. -/
theorem q_stat :
    EK θ (π - θ - ε) (aS θ ε) (bS θ ε) = QstarII θ ε ∧
      QdK θ ε (aS θ ε) (bS θ ε) = QstarII θ ε := by
  have hE : EK θ (π - θ - ε) (aS θ ε) (bS θ ε) = QstarII θ ε := by
    have := eK_line h (LipI.const _ 0) (LipI.const _ 0) rfl rfl 0
    simpa using this
  exact ⟨hE, by rw [QdK_eq_EK h.h0 h.h1 h.hε0 h.hε1 (contDiff_aS h) (contDiff_bS h) (aS_kap h)
    (bS_zero h), hE]⟩

/-- **Proposition 18.5.1(e)** (stationarity): `DQ_ϰ(d*)[L] = 0` for every `L ∈ H₀^ϰ`, i.e. the
derivative at `s = 0` of `s ↦ Q_ϰ(d* + s L)` is zero.
* for `Q_ϰ = EK` (the extension of Lemma 18.4.1) and every Lipschitz `L = (a, b)` on `[0, ϰ]` with
  `a(ϰ) = 0`, `b(0) = 0`;
* for `Q_ϰ = QdK = J(Γ_d)` (Section 18.4) and every `C²` such `L`.
In both cases `Q_ϰ(d* + s L) = Q*_II(θ, ε) + s² Ψ_ϰ(y_L)` for all `s`, and `Q_ϰ(d*) = Q*_II(θ, ε)`. -/
theorem prop1851e :
    (∀ La Lb : ℝ → ℝ, LipI (π - θ - ε) La → LipI (π - θ - ε) Lb → La (π - θ - ε) = 0 →
      Lb 0 = 0 →
      (∀ s : ℝ, EK θ (π - θ - ε) (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
        QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => EK θ (π - θ - ε) (fun t => aS θ ε t + s * La t)
        (fun t => bS θ ε t + s * Lb t)) 0 0) ∧
    (∀ La Lb : ℝ → ℝ, ContDiff ℝ 2 La → ContDiff ℝ 2 Lb → La (π - θ - ε) = 0 → Lb 0 = 0 →
      (∀ s : ℝ, QdK θ ε (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
        QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => QdK θ ε (fun t => aS θ ε t + s * La t)
        (fun t => bS θ ε t + s * Lb t)) 0 0) ∧
    EK θ (π - θ - ε) (aS θ ε) (bS θ ε) = QstarII θ ε ∧
    QdK θ ε (aS θ ε) (bS θ ε) = QstarII θ ε := by
  have hD : ∀ c : ℝ, HasDerivAt (fun s : ℝ => QstarII θ ε + s ^ 2 * c) 0 0 := fun c => by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c).const_add (QstarII θ ε)
    simpa using this
  refine ⟨fun La Lb lLa lLb hLa hLb => ?_, fun La Lb cLa cLb hLa hLb => ?_, q_stat h⟩
  · have hl := eK_line h lLa lLb hLa hLb
    exact ⟨hl, by rw [funext hl]; exact hD _⟩
  · have lLa : LipI (π - θ - ε) La := LipI.of_contDiff (cLa.of_le (by norm_num))
    have lLb : LipI (π - θ - ε) Lb := LipI.of_contDiff (cLb.of_le (by norm_num))
    have hl : ∀ s : ℝ, QdK θ ε (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
        QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb) := fun s => by
      rw [QdK_eq_EK h.h0 h.h1 h.hε0 h.hε1 ((contDiff_aS h).add (contDiff_const.mul cLa))
        ((contDiff_bS h).add (contDiff_const.mul cLb))
        (by simp only [hLa, mul_zero, add_zero]; exact aS_kap h)
        (by simp only [hLb, mul_zero, add_zero]; exact bS_zero h)]
      exact eK_line h lLa lLb hLa hLb s
    exact ⟨hl, by rw [funext hl]; exact hD _⟩

end Stat

end AngledSofa.Obtuse.P1851e
