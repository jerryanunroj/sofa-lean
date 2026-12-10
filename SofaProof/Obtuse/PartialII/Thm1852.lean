import SofaProof.Obtuse.PartialII.Thm1852Stat
import SofaProof.Obtuse.PartialII.Thm1852Area
import SofaProof.Obtuse.PartialII.Thm1852Bd
import SofaProof.Obtuse.PartialII.Thm1852Alg

/-!
# Theorem 18.5.2: `Q_ϰ(K) ≤ Q*_II(θ, ε)` for normalized `ϰ`-caps

For `π/2 < θ < π`, `0 < ε < γ`, `ϰ = γ − ε` and a `ϰ`-cap `K` with `a_K(ϰ) = ½ cos ε`, the proof of
Theorem 18.5.2 rests on the identity
`Q_ϰ(K) = Q*_II(θ, ε) + Ψ_ϰ(y_K − y_{d*})` (`qK_identity`),
where `y_{d*} = q* + w` is the curve of the stationary data of Section 18.5 (`Thm1852Stat`),
`η = y_K − y_{d*}` (`etaK1`, `etaK2`) and `Ψ_ϰ` is the concavity form (17.17) for a partial turn
(`PsiK`). The identity is exact: the integrand of `Q_ϰ(K) − Q*_II − Ψ_ϰ(η)` is the derivative of
the potential of `Thm1852Core`, and the endpoint terms cancel by `boundary` (`Thm1852Bd`).

The curve `η` lies in `𝒴_ϰ`: `η₂(0) = 0` (`K` meets the upper line, so `q₂(0) = ½`) and
`e₁(ϰ) · η(ϰ) = 0` (the normalization `a(ϰ) = ½ cos ε`).

`thm1852_of`: **Theorem 18.5.2** from the concavity of `Ψ_ϰ` on `𝒴_ϰ` (`PsiKNonpos`, Theorem
17.7.3 for a partial turn).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral Filter Topology
open scoped RealInnerProductSpace

namespace PartialQ

open Concavity Identity

/-- First coordinate of `η = y_K − y_{d*}`, with `y_{d*} = q* + w` the stationary curve. -/
def etaK1 (K : Set ℝ²) (θ ε t : ℝ) : ℝ :=
  yII K θ t 0 - qsx θ ε t - (1 + cos θ)⁻¹ * (sin (θ + t) + sin t)

/-- Second coordinate of `η = y_K − y_{d*}`. -/
def etaK2 (K : Set ℝ²) (θ ε t : ℝ) : ℝ :=
  yII K θ t 1 - qsy θ ε t - (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t)

/-- The tip cost `𝒯(x₀, x₁) = (s/4) [cos t* / cos γ̄ · d₋² − sin t* / sin γ̄ · d₊²]` of (17.17),
`t* = ε/2`, `d∓ = x₁ ∓ x₀`. -/
def tipCost (θ ε x0 x1 : ℝ) : ℝ :=
  sin θ / 4 * (cos (ε / 2) / cos (gbarII θ ε) * (x1 - x0) ^ 2 -
    sin (ε / 2) / sin (gbarII θ ε) * (x1 + x0) ^ 2)

/-- **The concavity form** `Ψ_ϰ` of (17.17) for a partial turn, `ϰ = γ − ε`:
`Ψ_ϰ(y) = (3/2) ∫_0^ϰ y × y' − ½ ∫_0^ϰ [(e₁ · y')² + (e₂ · y')²] − 𝒯(x₀, x₁)`, with
`x₀ = y₁(0)` and `x₁ = −v₁(ϰ) · y(ϰ) = y₁(ϰ) cos ε − y₂(ϰ) sin ε`. -/
def PsiK (θ ε : ℝ) (y1 y2 : ℝ → ℝ) : ℝ :=
  (3 / 2) * (∫ t in (0 : ℝ)..(π - θ - ε), (y1 t * deriv y2 t - y2 t * deriv y1 t)) -
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ - ε),
      ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
        (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2)) -
    tipCost θ ε (y1 0) (y1 (π - θ - ε) * cos ε - y2 (π - θ - ε) * sin ε)

/-- **Theorem 17.7.3** (concavity for partial turns), the inequality: for `π/2 < θ < π` and
`0 < ε < γ`, `Ψ_ϰ(y) ≤ 0` for every Lipschitz curve `y ∈ 𝒴_ϰ`, i.e. with `y₂(0) = 0` and
`e₁(ϰ) · y(ϰ) = sin ε · y₁(ϰ) + cos ε · y₂(ϰ) = 0`. -/
def PsiKNonpos : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π - θ → ∀ y1 y2 : ℝ → ℝ,
    LipI (π - θ - ε) y1 → LipI (π - θ - ε) y2 → y2 0 = 0 →
    sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0 → PsiK θ ε y1 y2 ≤ 0

/-- The potential `B` along the corner path: frame coordinates of `q*` and `η`, the stationary
radii, and `Q = q* + η`. -/
def Bfun (θ ε : ℝ) (n1 n2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Bfull (sin θ) (cos θ) (sin (θ + t) * qsx θ ε t - cos (θ + t) * qsy θ ε t)
    (cos (θ + t) * qsx θ ε t + sin (θ + t) * qsy θ ε t)
    (sin (θ + t) * n1 t - cos (θ + t) * n2 t) (cos (θ + t) * n1 t + sin (θ + t) * n2 t)
    (rhoAK θ ε t) (rhoCK θ ε t) (qsx θ ε t + n1 t) (qsy θ ε t + n2 t)

set_option maxHeartbeats 4000000 in
/-- **The identity of Theorem 18.5.2**: for a `ϰ`-cap with `a(ϰ) = ½ cos ε`,
`Q_ϰ(K) = Q*_II(θ, ε) + Ψ_ϰ(η)`, `η = y_K − y_{d*}`; and `η ∈ 𝒴_ϰ`. -/
theorem qK_identity {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {K : Set ℝ²} (hK : IsCapK θ (π - θ - ε) K)
    (hnorm : dataA K θ (π - θ - ε) = 1 / 2 * cos ε) :
    QK K θ (π - θ - ε) = QstarII θ ε + PsiK θ ε (etaK1 K θ ε) (etaK2 K θ ε) ∧
      LipI (π - θ - ε) (etaK1 K θ ε) ∧ LipI (π - θ - ε) (etaK2 K θ ε) ∧
      etaK2 K θ ε 0 = 0 ∧
      sin ε * etaK1 K θ ε (π - θ - ε) + cos ε * etaK2 K θ ε (π - θ - ε) = 0 := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hs := Crossings.sinθ_pos h0 h1
  have hs' := hs.ne'
  have hp : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have hkk : (1 + cos θ)⁻¹ = (1 - cos θ) * (sin θ)⁻¹ ^ 2 := by
    have e2 : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by nlinarith [sin_sq_add_cos_sq θ]
    have hm : 1 - cos θ ≠ 0 := by linarith [SupportII.cos_neg' h0 h1]
    rw [inv_pow, e2, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  have hθ : 0 ≤ θ := by linarith
  have h2c : 2 + cos θ ≠ 0 := (Teardrop.two_add_cos_pos θ).ne'
  -- the stationary data at the end of the turn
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
  obtain ⟨κ, hκ⟩ : ∃ κ, π - θ - ε = κ := ⟨_, rfl⟩
  rw [hκ] at hK hnorm t1 t2 t3 t4 hqxk hqyk hrAk hrC0 hrCk hQs
  rw [hκ]
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < π - θ := by linarith
  have hI := hK.isCapII h1 hθ hκ1.le
  have hFH := hK.fullHeight
  set n1 := etaK1 K θ ε with hn1def
  set n2 := etaK2 K θ ε with hn2def
  set k := (1 + cos θ)⁻¹ with hkdef
  have e0 : ∀ t, yII K θ t 0 = qsx θ ε t + k * (sin (θ + t) + sin t) + n1 t := fun t => by
    simp only [n1, etaK1]; ring
  have e1 : ∀ t, yII K θ t 1 = qsy θ ε t + k * (-cos (θ + t) - cos t) + n2 t := fun t => by
    simp only [n2, etaK2]; ring
  -- Lipschitz data on `[0, ϰ]`
  have mono : ∀ f : ℝ → ℝ, LipI (π - θ) f → LipI κ f := fun f ⟨L, hL⟩ =>
    ⟨L, hL.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  have cA := continuous_rhoAK (θ := θ) ε
  have cC := continuous_rhoCK (θ := θ) ε
  have ly0 := mono _ (FullTurn.lipI_yII h0 h1 hI hFH 0)
  have ly1 := mono _ (FullTurn.lipI_yII h0 h1 hI hFH 1)
  have lqx : LipI κ (qsx θ ε) := LipI.of_hasDerivAt (hasDerivAt_qsx ε h) (by fun_prop)
  have lqy : LipI κ (qsy θ ε) := LipI.of_hasDerivAt (hasDerivAt_qsy ε h) (by fun_prop)
  have lrA : LipI κ (rhoAK θ ε) := LipI.of_hasDerivAt (hasDerivAt_rhoAK ε h) (by fun_prop)
  have lrC : LipI κ (rhoCK θ ε) := LipI.of_hasDerivAt (hasDerivAt_rhoCK ε h) (by fun_prop)
  have l1 : LipI κ n1 :=
    (ly0.sub lqx).sub (LipI.of_contDiff (f := fun t => k * (sin (θ + t) + sin t)) (by fun_prop))
  have l2 : LipI κ n2 :=
    (ly1.sub lqy).sub (LipI.of_contDiff (f := fun t => k * (-cos (θ + t) - cos t)) (by fun_prop))
  have lA := mono _ (lipI_dataA h0 h1 hκ0 hκ1 hK)
  have lB := mono _ (lipI_dataB h0 h1 hκ0 hκ1 hK)
  have lq0 : LipI κ fun t => qII K θ t 0 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q0 h0 h1 hI hFH; exact mono _ ⟨L, hL⟩
  have lq1 : LipI κ fun t => qII K θ t 1 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q1 h0 h1 hI hFH; exact mono _ ⟨L, hL⟩
  -- `η₂(0) = 0`
  have hn20 : n2 0 = 0 := by
    have hq := qII_zero_one hs' hp hK.subset hFH
    rw [qII1_eq, e1, qsy_zero] at hq
    linarith
  -- the six integrands
  have b1 : BM κ fun t => dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2 :=
    ((BM.of_lip lA).pow 2).sub ((BM.deriv lA).pow 2)
  have b2 : BM κ fun t => dataB K t ^ 2 - deriv (dataB K) t ^ 2 :=
    ((BM.of_lip lB).pow 2).sub ((BM.deriv lB).pow 2)
  have b3 : BM κ fun t => qII K θ t 0 * deriv (fun t => qII K θ t 1) t :=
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
  have lB' : LipI κ (Bfun θ ε n1 n2) := by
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
      ((1 / 2) * (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2) +
        (1 / 2) * (dataB K t ^ 2 - deriv (dataB K) t ^ 2) +
        qII K θ t 0 * deriv (fun t => qII K θ t 1) t - 1 / 2 * (rhoAK θ ε t + rhoCK θ ε t) -
        (3 / 2) * (n1 t * deriv n2 t - n2 t * deriv n1 t) +
        (1 / 2) * ((deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
          (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2)) =
      Bfun θ ε n1 n2 κ - Bfun θ ε n1 n2 0 := by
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
    have hY0 : HasDerivAt (fun t => yII K θ t 0)
        ((-(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t) +
          k * (cos (θ + t) + cos t) + deriv n1 t) t :=
      ((hqx.add ((hS1.add (hasDerivAt_sin t)).const_mul k)).add hn1).congr_of_eventuallyEq
        (Eventually.of_forall fun x => e0 x)
    have hY1 : HasDerivAt (fun t => yII K θ t 1)
        ((-(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t) +
          k * (sin (θ + t) + sin t) + deriv n2 t) t := by
      have := (hqy.add (((hC1.neg).sub (hasDerivAt_cos t)).const_mul k)).add hn2
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => e1 x)).congr_deriv ?_
      ring
    have hA := (hS1.mul hY0).sub (hC1.mul hY1)
    have hB := ((hasDerivAt_sin t).mul hY0).sub ((hasDerivAt_cos t).mul hY1)
    have hQ1 : HasDerivAt (fun t => qII K θ t 1)
        ((-(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t) + deriv n2 t) t :=
      (hqy.add hn2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        show qII K θ x 1 = qsy θ ε x + n2 x
        rw [qII1_eq, e1]; ring)
    refine (core (s := sin θ) (c := cos θ) (iv := (sin θ)⁻¹) (k := k) (S := sin t) (C := cos t)
      (S1 := sin (θ + t)) (C1 := cos (θ + t)) (qx := qsx θ ε t) (qy := qsy θ ε t)
      (rA := rhoAK θ ε t) (rC := rhoCK θ ε t) (n1 := n1 t) (n2 := n2 t) (n1d := deriv n1 t)
      (n2d := deriv n2 t) (qxd := -(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t)
      (qyd := -(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t)
      ?_ ?_ ?_ ?_ ?_ ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by ring) (by ring) (by ring)
      (by ring) (div_eq_mul_inv _ _) (div_eq_mul_inv _ _) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (sin_add θ t) (cos_add θ t) hkk hiv hsc
      (cos_sq_add_sin_sq t)).symm
    · rw [dataA_eq' hs' K, e0, e1]
    · rw [show dataA K θ = _ from funext (dataA_eq' hs' K)]
      refine hA.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [dataB_eq' hs' K, e0, e1]
    · rw [show dataB K = _ from funext (dataB_eq' hs' K)]
      refine hB.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [qII0_eq, e0]; ring
    · exact hQ1.deriv
  -- the endpoint values
  set sh := sin (ε / 2)
  set ch := cos (ε / 2)
  set ich := (cos (ε / 2))⁻¹
  set ell := ellII θ ε
  set x0 := n1 0
  set x1 := n1 κ * (ch ^ 2 - sh ^ 2) - n2 κ * (2 * sh * ch) with hx1
  have hnorm' : dataA K θ κ = 1 / 2 * (ch ^ 2 - sh ^ 2) := by rw [hnorm, hce]
  have hqx' : qsx θ ε κ = -(sh * ich) - ell * (ch ^ 2 - sh ^ 2) := by
    rw [hqxk, tan_eq_sin_div_cos, hce, div_eq_mul_inv]
  have hqy' : qsy θ ε κ = -(1 / 2) + ell * (2 * sh * ch) := by rw [hqyk, hse]
  have hUk := alg_Uk t1 t2 hqx' hqy' hich hhc
  have hWk := alg_Wk t1 t2 hqx' hqy' hich hhc
  have haκ : dataA K θ κ = sin (θ + κ) * (qsx θ ε κ + k * (sin (θ + κ) + sin κ) + n1 κ) -
      cos (θ + κ) * (qsy θ ε κ + k * (-cos (θ + κ) - cos κ) + n2 κ) := by
    rw [dataA_eq' hs' K, e0, e1]
  have hNk := alg_Nk haκ t1 t2 t3 t4 hqx' hqy' hkk hnorm' hiv hich hsc hhc
  have hMk := alg_Mk hx1 t1 t2
  have hQxk := alg_Qxk hx1 t1 t2 hqx' hNk hhc
  have hQyk := alg_Qyk hx1 t1 t2 hqy' hNk hhc
  have ha0 : dataA K θ 0 = sin θ * (-ell + k * (sin θ + 0) + x0) -
      cos θ * (1 / 2 + k * (-cos θ - 1) + 0) := by
    rw [dataA_eq' hs' K, e0, e1, hn20, qsx_zero, qsy_zero]
    simp only [add_zero, sin_zero, cos_zero]
    rfl
  have ha0' := alg_a0 ha0 hkk hiv hsc
  have hbκ : dataB K κ = sin κ * (qsx θ ε κ + k * (sin (θ + κ) + sin κ) + n1 κ) -
      cos κ * (qsy θ ε κ + k * (-cos (θ + κ) - cos κ) + n2 κ) := by
    rw [dataB_eq' hs' K, e0, e1]
  have hbk := alg_bk hbκ haκ hx1 t1 t2 t3 t4 hqx' hqy' hkk hnorm' hiv hich hhc
  rw [← hkk] at hbk
  -- the tip
  have hV1 := tipK_e1 (K := K) h0 hκ0 hκ1
  have hV2 := tipK_e2 (K := K) h0 hκ0 hκ1
  rw [inner_e1', add_zero] at hV1
  rw [inner_e2'] at hV2
  set V := tipK K θ κ
  have hisg : (sin (gbarII θ ε))⁻¹ * sin (gbarII θ ε) = 1 := inv_mul_cancel₀ hsg.ne'
  have hicg : (cos (gbarII θ ε))⁻¹ * cos (gbarII θ ε) = 1 := inv_mul_cancel₀ hcg.ne'
  have hb2 := alg_b2 (b2 := V 0 * cos κ + V 1 * sin κ) (b1 := V 0 * cos θ + V 1 * sin θ) rfl
    hV1.symm rfl t3 t4 (sin_gbarII (θ := θ) (ε := ε)) hcg' hsc
  have hb1 := alg_b1 (b1 := V 0 * cos θ + V 1 * sin θ) rfl hV1.symm hV2.symm t3 t4 hisg hicg
    (sin_gbarII (θ := θ) (ε := ε)) hcg' hsc
  have hell : ell = (sh * ich + sin θ * rhoAK θ ε 0) / 2 := by
    show ellII θ ε = (sin (ε / 2) * (cos (ε / 2))⁻¹ + sin θ * rhoAK θ ε 0) / 2
    rw [ellII, rhoAK_zero, tan_eq_sin_div_cos]
    ring
  have hr0 : 1 / (2 + cos θ) * (2 + cos θ) = 1 := one_div_mul_cancel h2c
  have hbd := boundary hb2 hb1 ha0' hbk hell hrAk hkk hiv hisg hicg hich hr0
    (sin_gbarII (θ := θ) (ε := ε)) hcg' rfl hsc hhc
  -- the potential at the endpoints
  have eBk : Bfun θ ε n1 n2 κ = Bfull (sin θ) (cos θ) ((ch ^ 2 - sh ^ 2) / 2 - 1)
      (ell - sh ^ 3 * ich) 0 (-x1) (rhoAK θ ε κ) (rhoAK θ ε 0)
      (-(sh * ich) - ell * (ch ^ 2 - sh ^ 2) + x1 * (ch ^ 2 - sh ^ 2))
      (-(1 / 2) + ell * (2 * sh * ch) - x1 * (2 * sh * ch)) := by
    unfold Bfun
    rw [hUk, hWk, hNk, hMk, hrCk, hQxk, hQyk]
  have eB0 : Bfun θ ε n1 n2 0 = Bfull (sin θ) (cos θ) (-(sin θ * ell) - cos θ / 2)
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
    unfold Bfun
    rw [u0, w0, m0, m1, hrC0, q0, q1]
  -- the area, the slide and the tip cost
  have hxK := integral_xK_kappa h0 h1 hκ0 hκ1 hK
  have hP0 : PplusK K θ κ 0 = 0 := by
    simp only [PplusK, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [hnorm', t2]; ring
  have hP1 : PplusK K θ κ 1 = 1 / 2 := by simp [PplusK]
  have hPm : PminusK K θ κ 0 = -(sh * ich) := by
    simp only [PminusK, PiLp.toLp_apply, Matrix.cons_val_zero]
    have hsh : 0 < sh := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hnorm', t2, t1, div_eq_iff (by positivity)]
    linear_combination hhc + 2 * sh ^ 2 * hich
  have hq0k : qII K θ κ 0 = -(sh * ich) - ell * (ch ^ 2 - sh ^ 2) + x1 * (ch ^ 2 - sh ^ 2) := by
    rw [qII0_eq, e0, ← hQxk]; ring
  have hq1k : qII K θ κ 1 = -(1 / 2) + ell * (2 * sh * ch) - x1 * (2 * sh * ch) := by
    rw [qII1_eq, e1, ← hQyk]; ring
  have hT : tipCost θ ε (n1 0) (n1 κ * cos ε - n2 κ * sin ε) = sin θ / 4 *
      (ch * (cos (gbarII θ ε))⁻¹ * (x1 - x0) ^ 2 - sh * (sin (gbarII θ ε))⁻¹ * (x1 + x0) ^ 2) := by
    rw [tipCost, hce, hse]; ring
  have hI4 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := κ) (1 / 2 : ℝ)
    (fun t => rhoAK θ ε t + rhoCK θ ε t)
  refine ⟨?_, l1, l2, hn20, ?_⟩
  · have hQ : QK K θ κ = (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) +
        (∫ t in (0 : ℝ)..κ, qII K θ t 0 * deriv (fun t => qII K θ t 1) t) +
        1 / 2 * (qII K θ κ 0 + PminusK K θ κ 0) * (-(1 / 2) - qII K θ κ 1) := rfl
    rw [hQ, hxK, hP0, hP1, hPm, hq0k, hq1k, hQs, PsiK, hκ, hT, hnorm', t1]
    linear_combination hbd + hI4 - hlin + hE + eBk - eB0
  · rw [hse, hce]
    rw [t1, t2] at hNk
    linear_combination hNk

/-- **Theorem 18.5.2**: for `π/2 < θ < π`, `0 < ϰ < γ` and every `ϰ`-cap `K` with
`a_K(ϰ) = ½ cos ε`, `ε = γ − ϰ`, `Q_ϰ(K) ≤ Q*_II(θ, ε)`; from the identity `qK_identity` and the
concavity of `Ψ_ϰ` (`PsiKNonpos`, Theorem 17.7.3 for a partial turn). -/
theorem thm1852_of (hPsi : PsiKNonpos) : Thm1852 := by
  intro θ h0 h1 κ hκ0 hκ1 K hK hnorm
  obtain ⟨ε, rfl⟩ : ∃ ε, κ = π - θ - ε := ⟨π - θ - κ, by ring⟩
  have e : π - θ - (π - θ - ε) = ε := by ring
  rw [e] at hnorm ⊢
  obtain ⟨hid, l1, l2, hz, hn⟩ := qK_identity h0 h1 (by linarith) (by linarith) hK hnorm
  rw [hid]
  linarith [hPsi θ h0 h1 ε (by linarith) (by linarith) _ _ l1 l2 hz hn]

end PartialQ

end AngledSofa.Obtuse
