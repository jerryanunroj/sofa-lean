import SofaProof.Obtuse.PatternII.ReducedHeight
import SofaProof.Obtuse.PatternII.Identity

/-!
# Pattern II: loss under rescaling (Proposition 17.9.3), assembly

This file states the three ingredients of Proposition 17.9.3 and proves the proposition from them
(`prop1793_of`):

* `Thm1742Xi`: **Theorem 17.4.2** for `ξ ≥ 0`, the bound
  `A_ξ(K) ≤ Q_II(K) − (ξ/s) ∫ (F + G) + ξ² N₀`, `N₀ = γ/(1 + c) − 1/s`. Here
  `(F + G)/s = w × q'` ((17.3)), so `(1/s) ∫ (F + G) = armInt K θ = ∫ w × q'`.
* `Lem1792`: **Lemma 17.9.2** (the midpoint variation): the path
  `η* = (q + y_T − 2Z)/a = (w − (2/3)(R₁ + R₂))/a` belongs to `𝒴` and
  `Ψ(η) − ξ B(η) = Ψ(η − ξ η*) − ½ ξ² B(η*)`, with `−(a/2) B(η*) = 2T − ℓ − γ/(1 − a)`.
  Here `B(η) = (1/s) ∫ (f_η + g_η) = ∫ w × η'` (`Bw`), and `R₁ = A − q`, `R₂ = C − q` are the
  contact vectors of the teardrop (Lemma 14.1.5), so that `q = Z − (R₁ + R₂)/3`.
* `EdgeStar`: the edge estimate `(⋆)` of **Lemma 14.2.3**, `2 s (1 + a) ℓ ≥ 1`.

The remaining steps are proved here: Theorem 17.8.1 in the form `Q_II(K) = T + Ψ(y_K − y_{K_T})`
(`Identity.qIIIdentity`), the splitting `∫ w × q_K' = ∫ w × q_T' + B(y_K − y_{K_T})` with
`∫ w × q_T' = −∫ (ϱ_A + ϱ_C) = ℓ − 2T` (`armInt_capT`, by (14.9)), Theorem 17.7.3 for
`η − ξ η*` (`Concavity.psi_nonpos`), and the evaluation `a D = 1/(2s) − (1 + a/2) ℓ` of the proof
of Proposition 17.9.3 (`tear_identity`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace LossRescale

open Concavity

variable {θ : ℝ}

/-! ## Definitions -/

/-- `∫₀^γ w × y'` for a path `y = (y₁, y₂)`: the functional `B` of Lemma 17.9.2,
`B(η) = (1/s) ∫ (f_η + g_η)`, since `(e₁ − e₂)/s = 𝓡 w`. -/
def Bw (θ : ℝ) (y1 y2 : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π - θ), (wII θ t 0 * deriv y2 t - wII θ t 1 * deriv y1 t)

/-- `(1/s) ∫₀^γ (F + G) = ∫₀^γ w × q'` for a cap `K` ((17.3)). -/
def armInt (K : Set ℝ²) (θ : ℝ) : ℝ :=
  Bw θ (fun t => qII K θ t 0) (fun t => qII K θ t 1)

/-- `N₀ = γ/(1 + c) − 1/s` (Theorem 17.4.2). -/
def N0 (θ : ℝ) : ℝ := (π - θ) / (1 + cos θ) - 1 / sin θ

/-- The midpoint variation `η* = (q + y_T − 2Z)/a` of Lemma 17.9.2, first coordinate. With the
contact vectors `R₁ = A − q`, `R₂ = C − q` of the teardrop, `q = Z − (R₁ + R₂)/3`, so
`η* = (w − (2/3)(R₁ + R₂))/a`, `a = −c`. -/
def etaS1 (θ t : ℝ) : ℝ :=
  (wII θ t 0 - 2 / 3 * (Teardrop.R1x θ t + Teardrop.R2x θ t)) / -cos θ

/-- The midpoint variation, second coordinate. -/
def etaS2 (θ t : ℝ) : ℝ :=
  (wII θ t 1 - 2 / 3 * (Teardrop.R1y θ t + Teardrop.R2y θ t)) / -cos θ

/-! ## The named steps -/

/-- **Theorem 17.4.2** for `ξ ≥ 0` (the bound `A_ξ(K) ≤ Q_II(K) − (ξ/s) ∫ (F + G) + ξ² N₀`):
every cap of full height satisfying `(C_ξ)` obeys it. -/
def Thm1742Xi : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ξ : ℝ, 0 ≤ ξ → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K →
    CondCXi K θ ξ →
      areaXi K θ ξ ≤ ENNReal.ofReal (QII K θ - ξ * armInt K θ + ξ ^ 2 * N0 θ)

/-- **Lemma 17.9.2** (the midpoint variation): `η* ∈ 𝒴` with `λ_{η*} = 0`, the identity
`Ψ(η) − ξ B(η) = Ψ(η − ξ η*) − ½ ξ² B(η*)` for `η ∈ 𝒴`, and
`−(a/2) B(η*) = 2T − ℓ − γ/(1 − a)`, `a = −c`. -/
def Lem1792 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π →
    (LipI (π - θ) (etaS1 θ) ∧ LipI (π - θ) (etaS2 θ) ∧ etaS2 θ 0 = 0 ∧ etaS2 θ (π - θ) = 0 ∧
      etaS1 θ (π - θ) = etaS1 θ 0) ∧
    (∀ η1 η2 : ℝ → ℝ, LipI (π - θ) η1 → LipI (π - θ) η2 → η2 0 = 0 → η2 (π - θ) = 0 →
      ∀ ξ : ℝ, Psi θ η1 η2 - ξ * Bw θ η1 η2 =
        Psi θ (fun t => η1 t - ξ * etaS1 θ t) (fun t => η2 t - ξ * etaS2 θ t) -
          ξ ^ 2 / 2 * Bw θ (etaS1 θ) (etaS2 θ)) ∧
    -(-cos θ) / 2 * Bw θ (etaS1 θ) (etaS2 θ) =
      2 * Tarea θ - sin θ * Teardrop.ρA θ 0 - (π - θ) / (1 + cos θ)

/-- **Lemma 14.2.3**, the edge estimate `(⋆)`: `2 s ℓ ≥ 1/(1 + a)`, `ℓ = s ϱ_A(0)`, `a = −c`. -/
def EdgeStar : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → 1 ≤ 2 * sin θ * (1 - cos θ) * (sin θ * Teardrop.ρA θ 0)

/-! ## The teardrop terms -/

theorem wII_zero' (θ t : ℝ) : wII θ t 0 = (sin (θ + t) + sin t) / (1 + cos θ) := by
  simp only [wII, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e1_zero, e2_zero]
  ring

theorem wII_one' (θ t : ℝ) : wII θ t 1 = (-cos (θ + t) - cos t) / (1 + cos θ) := by
  simp only [wII, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e1_one, e2_one]
  ring

/-- `∫ w × q_T' = −∫ (ϱ_A + ϱ_C) = ℓ − 2T` ((14.9)): `w × v₁ = w × v₂ = 1`. -/
theorem armInt_capT (h0 : π / 2 < θ) (h1 : θ < π) :
    armInt (capT θ) θ = sin θ * Teardrop.ρA θ 0 - 2 * Tarea θ := by
  have h := FullTurn.angle h0 h1
  have hγ : 0 ≤ π - θ := by linarith
  have hc := (Crossings.onePlusCos_pos h0 h1).ne'
  have hpt : ∀ t ∈ Ioo 0 (π - θ),
      wII θ t 0 * deriv (fun t => qII (capT θ) θ t 1) t -
        wII θ t 1 * deriv (fun t => qII (capT θ) θ t 0) t =
      -(Teardrop.ρA θ t + Teardrop.ρC θ t) := by
    intro t ht
    have hn : Icc 0 (π - θ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have e1 : (fun t => qII (capT θ) θ t 1) =ᶠ[𝓝 t] Teardrop.qy θ := by
      filter_upwards [hn] with s hs
      rw [qII_capT h hs, Teardrop.q_eq]; simp
    have e0 : (fun t => qII (capT θ) θ t 0) =ᶠ[𝓝 t] Teardrop.qx θ := by
      filter_upwards [hn] with s hs
      rw [qII_capT h hs, Teardrop.q_eq]; simp
    rw [e1.deriv_eq, e0.deriv_eq, (Teardrop.hasDerivAt_qy θ t).deriv,
      (Teardrop.hasDerivAt_qx θ t).deriv, wII_zero', wII_one']
    field_simp
    have hcs : cos θ = cos (θ + t) * cos t + sin (θ + t) * sin t := by
      rw [← cos_sub]; ring_nf
    linear_combination (Teardrop.ρA θ t + Teardrop.ρC θ t) * hcs -
      Teardrop.ρA θ t * sin_sq_add_cos_sq (θ + t) - Teardrop.ρC θ t * sin_sq_add_cos_sq t
  rw [armInt, Bw, integral_congr_ioo hγ (ae_of_all _ hpt), intervalIntegral.integral_neg,
    intervalIntegral.integral_add ((Teardrop.continuous_ρA θ).intervalIntegrable _ _)
      ((Teardrop.continuous_ρC θ).intervalIntegrable _ _), h.integral_ρC,
    h.Tarea_eq_integral, h.edge_length.1]
  ring

/-- The evaluation in the proof of Proposition 17.9.3:
`(2 − a) T − ℓ − γ − a/s = 1/(2s) − (1 + a/2) ℓ`, `a = −c`, by (14.9), (14.10) and
`2 s² ϱ_A(γ) = 1 + 2a`. -/
theorem tear_identity (h0 : π / 2 < θ) (h1 : θ < π) :
    (2 + cos θ) * Tarea θ - sin θ * Teardrop.ρA θ 0 - (π - θ) + cos θ / sin θ =
      1 / (2 * sin θ) - (1 - cos θ / 2) * (sin θ * Teardrop.ρA θ 0) := by
  have h := FullTurn.angle h0 h1
  have hs := h.sin_pos.ne'
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hν := h.ν_pos.ne'
  have hnc := nu_chi h
  have hend := h.ρA_end
  have hendm : Teardrop.ρA θ (π - θ) =
      1 / (2 + cos θ) + Teardrop.m θ * (cos (Teardrop.X θ) + Teardrop.χ θ * sin (Teardrop.X θ)) := by
    rw [Teardrop.ρA, show Teardrop.ν θ * (π - θ - (π - θ) / 2) = Teardrop.X θ by
      rw [← h.ν_mul_half_gamma]; ring]
  have key := hendm.symm.trans hend
  rw [h.Tarea_eq_integral, h.edge_length.1, h.integral_ρA, h.ρA_zero_eq]
  field_simp
  field_simp at key
  linear_combination Teardrop.ν θ * key +
    (-4 * Teardrop.m θ * sin θ * sin (Teardrop.X θ) * (2 + cos θ)) * hnc

/-! ## The splitting of `∫ w × q'` -/

theorem lipI_q {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    (hFH : IsFullHeight K) (i : Fin 2) : LipI (π - θ) fun t => qII K θ t i := by
  fin_cases i
  · obtain ⟨L, hL⟩ := Crossings.lip_q0 h0 h1 hK hFH; exact ⟨L, hL⟩
  · obtain ⟨L, hL⟩ := Crossings.lip_q1 h0 h1 hK hFH; exact ⟨L, hL⟩

theorem bm_w (θ : ℝ) (i : Fin 2) : BM (π - θ) fun t => wII θ t i := by
  refine BM.of_continuous ?_
  fin_cases i
  · simp only [Fin.zero_eta]; simp_rw [wII_zero']; fun_prop
  · simp only [Fin.mk_one]; simp_rw [wII_one']; fun_prop

theorem bm_armIntegrand {y1 y2 : ℝ → ℝ} (l1 : LipI (π - θ) y1) (l2 : LipI (π - θ) y2) :
    BM (π - θ) fun t => wII θ t 0 * deriv y2 t - wII θ t 1 * deriv y1 t :=
  ((bm_w θ 0).mul (BM.deriv l2)).sub ((bm_w θ 1).mul (BM.deriv l1))

/-- `∫ w × q_K' = ∫ w × q_T' + B(y_K − y_{K_T})`: `q_K − q_T = y_K − y_{K_T}` and `B` is
linear. -/
theorem armInt_split {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    (hFH : IsFullHeight K) :
    armInt K θ = armInt (capT θ) θ + Bw θ (FullTurn.etaK1 K θ) (FullTurn.etaK2 K θ) := by
  have h := FullTurn.angle h0 h1
  have hγ : 0 ≤ π - θ := by linarith
  have hT := isCapII_capT h0.le h1
  have hTF := FullTurn.isFullHeight_capT h
  have l1 := FullTurn.lipI_etaK1 h0 h1 hK hFH
  have l2 := FullTurn.lipI_etaK2 h0 h1 hK hFH
  have hsplit : ∀ i : Fin 2, (fun t => qII K θ t i) =
      fun t => qII (capT θ) θ t i + (yII K θ t i - yII (capT θ) θ t i) := by
    intro i; funext t; rw [FullTurn.yII_eq, FullTurn.yII_eq]; simp
  have hdT : ∀ i : Fin 2, ∀ t ∈ Ioo 0 (π - θ), DifferentiableAt ℝ (fun t => qII (capT θ) θ t i) t := by
    intro i t ht
    have hn : Icc 0 (π - θ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have e : (fun t => qII (capT θ) θ t i) =ᶠ[𝓝 t] fun t => Teardrop.q θ t i := by
      filter_upwards [hn] with s hs
      rw [qII_capT h hs]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    fin_cases i
    · simp only [Fin.zero_eta, Teardrop.q_eq]
      exact (Teardrop.hasDerivAt_qx θ t).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)
    · simp only [Fin.mk_one, Teardrop.q_eq]
      exact (Teardrop.hasDerivAt_qy θ t).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)
  have hpt : ∀ᵐ t, t ∈ Ioo 0 (π - θ) →
      wII θ t 0 * deriv (fun t => qII K θ t 1) t - wII θ t 1 * deriv (fun t => qII K θ t 0) t =
        (wII θ t 0 * deriv (fun t => qII (capT θ) θ t 1) t -
          wII θ t 1 * deriv (fun t => qII (capT θ) θ t 0) t) +
        (wII θ t 0 * deriv (FullTurn.etaK2 K θ) t - wII θ t 1 * deriv (FullTurn.etaK1 K θ) t) := by
    filter_upwards [l1.ae_diff hγ, l2.ae_diff hγ] with t d1 d2 ht
    have k : ∀ i : Fin 2, DifferentiableAt ℝ (fun t => yII K θ t i - yII (capT θ) θ t i) t →
        deriv (fun t => qII K θ t i) t = deriv (fun t => qII (capT θ) θ t i) t +
          deriv (fun t => yII K θ t i - yII (capT θ) θ t i) t := by
      intro i hd
      rw [hsplit i]
      exact deriv_add (hdT i t ht) hd
    have e1 : FullTurn.etaK1 K θ = fun t => yII K θ t 0 - yII (capT θ) θ t 0 := rfl
    have e2 : FullTurn.etaK2 K θ = fun t => yII K θ t 1 - yII (capT θ) θ t 1 := rfl
    rw [e1] at d1; rw [e2] at d2
    rw [k 0 (d1 ht), k 1 (d2 ht), e1, e2]
    ring
  rw [armInt, armInt, Bw, Bw, Bw, integral_congr_ioo hγ hpt, intervalIntegral.integral_add
    ((bm_armIntegrand (lipI_q h0 h1 hT hTF 0) (lipI_q h0 h1 hT hTF 1)).ii hγ)
    ((bm_armIntegrand l1 l2).ii hγ)]

/-! ## Proposition 17.9.3 -/

/-- **Proposition 17.9.3** from Theorem 17.4.2 (general `ξ`), Lemma 17.9.2 and the edge
estimate `(⋆)` of Lemma 14.2.3. -/
theorem prop1793_of (h1742 : Thm1742Xi) (h1792 : Lem1792) (hstar : EdgeStar) : Prop1793 := by
  intro θ h0 h1 ξ hξ K hK hFH hC
  refine (h1742 θ h0 h1 ξ hξ K hK hFH hC).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := Crossings.sinθ_pos h0 h1
  have hc := SupportII.cos_neg' h0 h1
  have hc1 := Crossings.onePlusCos_pos h0 h1
  obtain ⟨⟨lS1, lS2, aS, bS, -⟩, hsq, hval⟩ := h1792 θ h0 h1
  have l1 := FullTurn.lipI_etaK1 h0 h1 hK hFH
  have l2 := FullTurn.lipI_etaK2 h0 h1 hK hFH
  have a2 := FullTurn.etaK2_zero h0 h1 hK hFH
  have b2 := FullTurn.etaK2_gamma h0 h1 hK hFH
  have hQ := Identity.qIIIdentity θ h0 h1 K hK hFH
  have hJ := armInt_split h0 h1 hK hFH
  rw [armInt_capT h0 h1] at hJ
  have hS := hsq _ _ l1 l2 a2 b2 ξ
  have hn := (psi_nonpos (FullTurn.angle h0 h1) h0 (l1.sub (lS1.const_mul ξ)) (l2.sub (lS2.const_mul ξ))
    (by simp [a2, aS]) (by simp [b2, bS])).1
  have hT := tear_identity h0 h1
  have hst := hstar θ h0 h1
  rw [hQ, hJ, N0]
  set T := Tarea θ
  set ℓ := sin θ * Teardrop.ρA θ 0
  set B := Bw θ (etaS1 θ) (etaS2 θ)
  set γ := π - θ
  -- the quadratic coefficient: `−B/2 + N₀ ≤ T + ℓ/2`
  have hK1 : 2 * T - ℓ - γ + cos θ / sin θ + cos θ * T + cos θ * ℓ / 2 ≤ 0 := by
    have : 1 / (2 * sin θ) ≤ (1 - cos θ) * ℓ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hK2 : -cos θ * (-B / 2 + (γ / (1 + cos θ) - 1 / sin θ) - T - ℓ / 2) ≤ 0 := by
    have e : -cos θ * (-B / 2 + (γ / (1 + cos θ) - 1 / sin θ) - T - ℓ / 2) =
        (2 * T - ℓ - γ / (1 + cos θ)) - cos θ * γ / (1 + cos θ) + cos θ / sin θ +
          cos θ * T + cos θ * ℓ / 2 := by
      rw [← hval]; field_simp; ring
    have e2 : γ / (1 + cos θ) + cos θ * γ / (1 + cos θ) = γ := by
      field_simp
    rw [e]; linarith
  have hK3 : -B / 2 + (γ / (1 + cos θ) - 1 / sin θ) - T - ℓ / 2 ≤ 0 := by
    by_contra hp; rw [not_le] at hp
    linarith [mul_pos (neg_pos.2 hc) hp]
  have hξ2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ξ) hK3
  nlinarith [hS, hn]

end LossRescale

end AngledSofa.Obtuse
