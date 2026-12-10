import SofaProof.Paper.Ch17_L1771
import SofaProof.Paper.Ch17_L1772
import SofaProof.Paper.Ch17_T1781
import SofaProof.Paper.Ch17_L1753
import SofaProof.Paper.Ch14_L1423
import SofaProof.Obtuse.PartialII.PsiK

/-!
# Theorem 17.7.3 (Concavity for full and partial turns), as printed

**Theorem 17.7.3.** For `π/2 < θ < π` and `0 < κ ≤ γ`, each `y ∈ 𝒴_κ` admits a decomposition
`y = y_e + η` with `η` zero at both ends and
`Ψ_κ(y) = Ψ_κ(η) − ((s cos t*/4) (N₁/(D₁ cos γ̄)) d₋² + (s sin t*/4) (N₂/(D₂ sin γ̄)) d₊²)`
(17.21). Here `Ψ_κ(η) ≤ −‖η‖²_{L²}/2`. The form is negative definite for a partial turn. For a
full turn, with `λ = y₁(γ) − y₁(0)`, `Ψ(η) − Ψ(y) = s Ξ λ²/(4|c|(2 + c) D) = s² Φ₊ ℓ λ²/(2|c| D)`
(17.22), where `ℓ` is the length of a horizontal edge of the teardrop. In this case the null space
consists of horizontal translations, both for `Ψ` and for `Q₂`.

## Conventions

* `γ = π − θ`, `κ = γ − ε` with `0 ≤ ε < γ` (so `0 < κ ≤ γ`), `t* = ε/2`, `γ̄ = γ − t*`
  (`Obtuse.gbarII`), `s = sin θ`, `c = cos θ`.
* Following the repository's convention for Chapters 17 and 18, the `W^{1,2}` curves of the paper
  are Lipschitz curves (`Concavity.LipI`). `𝒴_κ` is the set of Lipschitz `y = (y₁, y₂)` on
  `[0, κ]` with `y(0) = (x₀, 0)` and `y(κ) = −x₁ v₁(κ)`, i.e. `y₂(0) = 0` and
  `e₁(κ) · y(κ) = sin ε · y₁(κ) + cos ε · y₂(κ) = 0`; then `x₀ = y₁(0)` and
  `x₁ = y₁(κ) cos ε − y₂(κ) sin ε` (`x1K`), `d∓ = x₁ ∓ x₀`.
* `Ψ_κ` is `PartialQ.PsiK` (17.17); `Ψ = Ψ_γ` is `Concavity.Psi` (17.16) (`psiK_zero`).
* `D₁, D₂, N₁, N₂` are `PartialQ.D1K`, `D2K`, `N1K`, `N2K` (17.20); `D = Concavity.Dc`,
  `Ξ = Paper.L1423.xi`, `Φ₊ = Paper.L1423.phiP`, `ℓ = Teardrop.edgeLength = s ϱ_A(0)` (the edge
  length, Lemma 14.2.3).
* `y_e` (`ye1`, `ye2`) is the stationary curve with the endpoints of `y`, built from the two modes
  (`PartialQ.YK1`, `YK2`) with amplitudes `2 D₁ P = 3 d₋ cos t*`, `2 D₂ P₂ = −3 d₊ sin t*`;
  `η = y − y_e`.
* `Q₂` is `L1753.Q2` on `H₀` (Lemma 17.5.3, `C²` data).

## Main results

* `decomp`: (17.21) and `Ψ_κ(η) ≤ −‖η‖²/2`, for all `0 ≤ ε < γ`.
* `psiK_negDef`: for `0 < ε`, `Ψ_κ(y) ≤ 0`, with equality only for `y = 0`.
* `full_turn_gap`: (17.22). `psi_null`: the null space of `Ψ`. `Q2_null`: the null space of
  `Q₂`.
* `theorem1773`: all of the above together.

The proof follows the printed one. The existing pieces are `PartialQ.integral_splitK` (the
splitting), `PartialQ.psiK_YK` (the value of `Ψ_κ(y_e)`, for `ε > 0`), `PartialQ.YK_end`,
`L1771.lemma1771` (Lemma 17.7.1 with the gap) and `L1772.lem1772` (Lemma 17.7.2 for
`0 ≤ ε < γ`); `YK_end'` and `psiK_YK'` repeat the two proofs for `0 ≤ ε`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PartialQ.T1773

open Real Set MeasureTheory intervalIntegral Filter Topology Concavity

variable {θ ε : ℝ}

/-- The second endpoint coordinate `x₁ = −v₁(ϰ) · y(ϰ) = y₁(ϰ) cos ε − y₂(ϰ) sin ε`. -/
def x1K (θ ε : ℝ) (y1 y2 : ℝ → ℝ) : ℝ :=
  y1 (π - θ - ε) * cos ε - y2 (π - θ - ε) * sin ε

/-- The stationary curve `y_e` with the endpoints of `y` (Section 17.7, "The stationary curve with
prescribed endpoints"), first coordinate: the two-mode curve of `PartialQ.YK1` with the
amplitudes `P, P₂` fixed by `2 D₁ P = 3 d₋ cos t*`, `2 D₂ P₂ = −3 d₊ sin t*`. -/
def ye1 (θ ε : ℝ) (y1 y2 : ℝ → ℝ) : ℝ → ℝ :=
  YK1 θ ε (PK θ ε (y1 0) (x1K θ ε y1 y2)) (P2K θ ε (y1 0) (x1K θ ε y1 y2)) (y1 0)

/-- The stationary curve `y_e`, second coordinate. -/
def ye2 (θ ε : ℝ) (y1 y2 : ℝ → ℝ) : ℝ → ℝ :=
  YK2 θ ε (PK θ ε (y1 0) (x1K θ ε y1 y2)) (P2K θ ε (y1 0) (x1K θ ε y1 y2))

/-- The endpoint cost in (17.21):
`(s cos t*/4) (N₁/(D₁ cos γ̄)) d₋² + (s sin t*/4) (N₂/(D₂ sin γ̄)) d₊²`, `t* = ε/2`. -/
def endCost (θ ε x0 x1 : ℝ) : ℝ :=
  sin θ * cos (ε / 2) / 4 * (N1K θ ε / (D1K θ ε * cos (gbarII θ ε))) * (x1 - x0) ^ 2 +
    sin θ * sin (ε / 2) / 4 * (N2K θ ε / (D2K θ ε * sin (gbarII θ ε))) * (x1 + x0) ^ 2

section Closed

variable (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ)
include h0 h1 hε0 hε1

omit h1 in
theorem cos_gbar_pos'' : 0 < cos (gbarII θ ε) := by
  have := pi_pos; unfold gbarII; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

omit h1 in
theorem sin_gbar_pos'' : 0 < sin (gbarII θ ε) := by
  have := pi_pos; unfold gbarII; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The endpoint conditions of the stationary curve for `0 ≤ ε < γ` (`PartialQ.YK_end` assumes
`0 < ε`). -/
theorem YK_end' (x0 x1 : ℝ) :
    YK1 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) x0 (π - θ - ε) = x1 * cos ε ∧
      YK2 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) (π - θ - ε) = -(x1 * sin ε) := by
  have hD1 := (L1772.D1K_pos' h0 h1 hε0 hε1).ne'
  have hD2 := (L1772.D2K_pos' h0 h1 hε0 hε1).ne'
  have hθκ : θ + (π - θ - ε) = π - ε := by ring
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  have hck : cos (π - θ - ε) = -cos θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      sin θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [cos_kappa, cos_eps_half ε, sin_eps_half ε]
  have hsk : sin (π - θ - ε) = sin θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      cos θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [sin_kappa, cos_eps_half ε, sin_eps_half ε]
  have hd1 : D1K θ ε = FpK θ ε * cos (ε / 2) + GpK θ ε * (-cos θ * cos (ε / 2) +
      sin θ * sin (ε / 2)) := by rw [D1K, cos_gbarII]
  have hd2 : D2K θ ε = HpK θ ε * (sin θ * cos (ε / 2) + cos θ * sin (ε / 2)) -
      HmK θ ε * sin (ε / 2) := by rw [D2K, sin_gbarII]
  constructor
  · simp only [YK1, pK2, hθκ, cos_pi_sub, add_zero, cos_zero, mul_one]
    exact alg_YK1 (fK_kappa _ _) (gK_kappa _ _) (fK_zero _ _) (gK_zero _ _) rfl rfl
      (cos_eps_half ε) hck (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2) hd1 hd2 hhc
  · simp only [YK2, pK1, hθκ, sin_pi_sub, add_zero, sin_zero, mul_zero, sub_zero]
    exact alg_YK2 (fK_kappa _ _) (gK_kappa _ _) (fK_zero _ _) rfl rfl
      (sin_eps_half ε) hsk (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2) hd1 hd2 hhc

/-- The area of the stationary curve for `0 ≤ ε < γ` (`PartialQ.psiK_YK` assumes `0 < ε`). -/
theorem psiK_YK' (x0 x1 : ℝ) :
    PsiK θ ε (YK1 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1) x0) (YK2 θ ε (PK θ ε x0 x1) (P2K θ ε x0 x1)) =
      -(sin θ / 4) * (cos (ε / 2) * N1K θ ε * (D1K θ ε)⁻¹ * (cos (gbarII θ ε))⁻¹ * (x1 - x0) ^ 2 +
        sin (ε / 2) * N2K θ ε * (D2K θ ε)⁻¹ * (sin (gbarII θ ε))⁻¹ * (x1 + x0) ^ 2) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hD1 := (L1772.D1K_pos' h0 h1 hε0 hε1).ne'
  have hD2 := (L1772.D2K_pos' h0 h1 hε0 hε1).ne'
  have hcg := (cos_gbar_pos'' h0 hε0 hε1).ne'
  have hsg := (sin_gbar_pos'' h0 hε0 hε1).ne'
  have hθκ : θ + (π - θ - ε) = π - ε := by ring
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  have hck : cos (π - θ - ε) = -cos θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      sin θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [cos_kappa, cos_eps_half ε, sin_eps_half ε]
  have hsk : sin (π - θ - ε) = sin θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      cos θ * (2 * sin (ε / 2) * cos (ε / 2)) := by
    rw [sin_kappa, cos_eps_half ε, sin_eps_half ε]
  obtain ⟨e1, e2⟩ := YK_end' h0 h1 hε0 hε1 x0 x1
  set P := PK θ ε x0 x1 with hP
  set P2 := P2K θ ε x0 x1 with hP2
  have e10 : YK1 θ ε P P2 x0 0 = x0 := by simp [YK1]
  have e20 : YK2 θ ε P P2 0 = 0 := by simp [YK2]
  have p1k : pK1 θ ε P P2 (π - θ - ε) =
      fK θ ε P P2 (π - θ - ε) * sin ε - gK θ ε P P2 (π - θ - ε) * sin (π - θ - ε) := by
    rw [pK1, hθκ, sin_pi_sub]
  have p2k : pK2 θ ε P P2 (π - θ - ε) =
      fK θ ε P P2 (π - θ - ε) * cos ε + gK θ ε P P2 (π - θ - ε) * cos (π - θ - ε) := by
    rw [pK2, hθκ, cos_pi_sub]; ring
  have p10 : pK1 θ ε P P2 0 = fK θ ε P P2 0 * sin θ := by simp [pK1]
  rw [psiK_YK_eq h, e1, e2, e10, e20, p1k, p2k, p10, tipCost, N1K, N2K]
  linear_combination alg_val (gK_kappa (θ := θ) (ε := ε) P P2) (fK_zero (θ := θ) (ε := ε) P P2)
    hP hP2 (cos_eps_half ε) (sin_eps_half ε) hsk hck (inv_mul_cancel₀ hD1) (inv_mul_cancel₀ hD2)
    (inv_mul_cancel₀ hcg) (inv_mul_cancel₀ hsg) hhc

/-- **`Ψ_ϰ(η) ≤ −‖η‖²_{L²}/2`** for Lipschitz `η` vanishing at both ends of `[0, ϰ]` (proof of
Theorem 17.7.3): extend `η` by zero to `[0, γ]` and apply Lemma 17.7.1 (`L1771.lemma1771`). -/
theorem psiK_closed_gap {η1 η2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) η1) (l2 : LipI (π - θ - ε) η2)
    (a1 : η1 0 = 0) (a2 : η2 0 = 0) (b1 : η1 (π - θ - ε) = 0) (b2 : η2 (π - θ - ε) = 0) :
    PsiK θ ε η1 η2 ≤ -(1 / 2) * ∫ t in (0 : ℝ)..(π - θ - ε), (η1 t ^ 2 + η2 t ^ 2) := by
  have hpi := pi_pos
  set κ := π - θ - ε with hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hκγ : κ ≤ π - θ := by linarith
  have hγ0 : 0 < π - θ := by linarith
  have hγ1 : π - θ ≤ π / 2 := by linarith
  set e1 : ℝ → ℝ := fun t => η1 (min t κ) with he1
  set e2 : ℝ → ℝ := fun t => η2 (min t κ) with he2
  have m1 : LipI (π - θ) e1 := lipI_extend hκ0 l1
  have m2 : LipI (π - θ) e2 := lipI_extend hκ0 l2
  have c10 : e1 0 = 0 := by simp [he1, min_eq_left hκ0, a1]
  have c20 : e2 0 = 0 := by simp [he2, min_eq_left hκ0, a2]
  have c1γ : e1 (π - θ) = 0 := by simp only [he1]; rw [min_eq_right hκγ, b1]
  have c2γ : e2 (π - θ) = 0 := by simp only [he2]; rw [min_eq_right hκγ, b2]
  have hcc := L1771.lemma1771 hγ0 hγ1 m1 m2 c10 c20 c1γ c2γ
  have hrw : ∀ t, (deriv e1 t * sin (π - θ - t) + deriv e2 t * cos (π - θ - t)) ^ 2 =
      (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 := fun t => by
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub, cos_pi_sub]; ring
  simp only [hrw] at hcc
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  have iA : IntervalIntegrable (fun t => e1 t * deriv e2 t - e2 t * deriv e1 t) volume 0 (π - θ) :=
    (((BM.of_lip m1).mul (BM.deriv m2)).sub ((BM.of_lip m2).mul (BM.deriv m1))).ii hγ0.le
  have iB : IntervalIntegrable (fun t => (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 +
      (deriv e1 t * sin t - deriv e2 t * cos t) ^ 2) volume 0 (π - θ) :=
    (((((BM.deriv m1).mul (bc _ (by fun_prop))).sub ((BM.deriv m2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv m1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv m2).mul (bc _ (by fun_prop)))).pow 2)).ii hγ0.le
  have iC : IntervalIntegrable (fun t => e1 t ^ 2 + e2 t ^ 2) volume 0 (π - θ) :=
    (((BM.of_lip m1).pow 2).add ((BM.of_lip m2).pow 2)).ii hγ0.le
  have eA := integral_extend hκ0 hκγ b1 b2 (fun _ a b da db => a * db - b * da)
    (fun _ => by ring) iA
  have eB := integral_extend hκ0 hκγ b1 b2
    (fun t _ _ da db => (da * sin (θ + t) - db * cos (θ + t)) ^ 2 + (da * sin t - db * cos t) ^ 2)
    (fun _ => by ring) iB
  have eC := integral_extend hκ0 hκγ b1 b2 (fun _ a b _ _ => a ^ 2 + b ^ 2) (fun _ => by ring) iC
  rw [eA, eB, eC] at hcc
  rw [PsiK, a1, b1, b2]
  simp only [tipCost, zero_mul, sub_self]
  norm_num
  linarith

/-- **(17.21)**: the decomposition `y = y_e + η` with `η` zero at both ends,
`Ψ_ϰ(y) = Ψ_ϰ(η) − endCost`, and `Ψ_ϰ(η) ≤ −‖η‖²/2`. -/
theorem decomp {y1 y2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) y1) (l2 : LipI (π - θ - ε) y2)
    (a2 : y2 0 = 0) (b2 : sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0) :
    LipI (π - θ - ε) (fun t => y1 t - ye1 θ ε y1 y2 t) ∧
      LipI (π - θ - ε) (fun t => y2 t - ye2 θ ε y1 y2 t) ∧
      y1 0 - ye1 θ ε y1 y2 0 = 0 ∧ y2 0 - ye2 θ ε y1 y2 0 = 0 ∧
      y1 (π - θ - ε) - ye1 θ ε y1 y2 (π - θ - ε) = 0 ∧
      y2 (π - θ - ε) - ye2 θ ε y1 y2 (π - θ - ε) = 0 ∧
      PsiK θ ε y1 y2 = PsiK θ ε (fun t => y1 t - ye1 θ ε y1 y2 t)
          (fun t => y2 t - ye2 θ ε y1 y2 t) - endCost θ ε (y1 0) (x1K θ ε y1 y2) ∧
      PsiK θ ε (fun t => y1 t - ye1 θ ε y1 y2 t) (fun t => y2 t - ye2 θ ε y1 y2 t) ≤
        -(1 / 2) * ∫ t in (0 : ℝ)..(π - θ - ε),
          ((y1 t - ye1 θ ε y1 y2 t) ^ 2 + (y2 t - ye2 θ ε y1 y2 t) ^ 2) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hκ0 : 0 ≤ π - θ - ε := by linarith
  set κ := π - θ - ε with hκ
  set x0 := y1 0 with hx0
  set x1 := x1K θ ε y1 y2 with hx1
  obtain ⟨e1, e2⟩ := YK_end' h0 h1 hε0 hε1 x0 x1
  set P := PK θ ε x0 x1 with hP
  set P2 := P2K θ ε x0 x1 with hP2
  have hY1 : ye1 θ ε y1 y2 = YK1 θ ε P P2 x0 := rfl
  have hY2 : ye2 θ ε y1 y2 = YK2 θ ε P P2 := rfl
  rw [hY1, hY2]
  set Y1 := YK1 θ ε P P2 x0 with hY1'
  set Y2 := YK2 θ ε P P2 with hY2'
  have lY1 : LipI κ Y1 := LipI.of_contDiff (contDiff_YK1 h P P2 x0)
  have lY2 : LipI κ Y2 := LipI.of_contDiff (contDiff_YK2 h P P2)
  have Y10 : Y1 0 = x0 := by simp [hY1', YK1]
  have Y20 : Y2 0 = 0 := by simp [hY2', YK2]
  have py := sin_sq_add_cos_sq ε
  have z10 : y1 0 - Y1 0 = 0 := by rw [Y10]; ring
  have z20 : y2 0 - Y2 0 = 0 := by rw [Y20, a2]; ring
  have z1k : y1 κ - Y1 κ = 0 := by
    rw [e1, hx1, x1K]; linear_combination (sin ε) * b2 - (y1 κ) * py
  have z2k : y2 κ - Y2 κ = 0 := by
    rw [e2, hx1, x1K]; linear_combination (cos ε) * b2 - (y2 κ) * py
  have lη1 : LipI κ (fun t => y1 t - Y1 t) := l1.sub lY1
  have lη2 : LipI κ (fun t => y2 t - Y2 t) := l2.sub lY2
  refine ⟨lη1, lη2, z10, z20, z1k, z2k, ?_, psiK_closed_gap h0 h1 hε0 hε1 lη1 lη2 z10 z20 z1k z2k⟩
  have hsplit := integral_splitK (ε := ε) h hκ0 P P2 x0 l1 l2 z10 z20 z1k z2k
  have hYe := psiK_YK' h0 h1 hε0 hε1 x0 x1
  have hη := psiK_eq_integral hκ0 lη1 lη2
  rw [z10, z1k, z2k] at hη
  have ht0 : tipCost θ ε 0 (0 * cos ε - 0 * sin ε) = 0 := by simp [tipCost]
  rw [ht0, sub_zero] at hη
  have hYe' := psiK_eq_integral hκ0 lY1 lY2
  rw [Y10, e1, e2] at hYe'
  have ht : x1 * cos ε * cos ε - -(x1 * sin ε) * sin ε = x1 := by
    linear_combination x1 * py
  rw [ht] at hYe'
  rw [psiK_eq_integral hκ0 l1 l2, hsplit, hη]
  have hx1' : y1 κ * cos ε - y2 κ * sin ε = x1 := by rw [hx1, x1K]
  rw [hx1']
  have : (∫ t in (0 : ℝ)..κ, Fint θ Y1 Y2 t) - tipCost θ ε x0 x1 = -endCost θ ε x0 x1 := by
    rw [← hYe', hYe, endCost]; ring
  linarith

/-- The two endpoint coefficients of (17.21): the first is positive for `0 ≤ ε < γ`, the second
is positive for `0 < ε` and vanishes at `ε = 0`. -/
theorem endCost_coeffs :
    0 < sin θ * cos (ε / 2) / 4 * (N1K θ ε / (D1K θ ε * cos (gbarII θ ε))) ∧
      0 ≤ sin θ * sin (ε / 2) / 4 * (N2K θ ε / (D2K θ ε * sin (gbarII θ ε))) ∧
      (0 < ε → 0 < sin θ * sin (ε / 2) / 4 * (N2K θ ε / (D2K θ ε * sin (gbarII θ ε)))) := by
  have hpi := pi_pos
  obtain ⟨hD1, hD2, hN2, -, hN1⟩ := L1772.lem1772 h0 h1 hε0 hε1
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  have hc2 : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs2 : 0 ≤ sin (ε / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcg := cos_gbar_pos'' h0 hε0 hε1
  have hsg := sin_gbar_pos'' h0 hε0 hε1
  refine ⟨by positivity, by positivity, fun hε => ?_⟩
  have : 0 < sin (ε / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

end Closed

/-- `y_e = 0` when both endpoints are at the origin. -/
theorem YK_zero (θ ε t : ℝ) : YK1 θ ε (PK θ ε 0 0) (P2K θ ε 0 0) 0 t = 0 ∧
    YK2 θ ε (PK θ ε 0 0) (P2K θ ε 0 0) t = 0 := by
  have hP : PK θ ε 0 0 = 0 := by simp [PK]
  have hP2 : P2K θ ε 0 0 = 0 := by simp [P2K]
  rw [hP, hP2]
  simp [YK1, YK2, pK1, pK2, fK, gK]

/-- **Theorem 17.7.3**, partial turn (`0 < ε < γ`): `Ψ_ϰ` is negative definite on `𝒴_ϰ`,
`Ψ_ϰ(y) ≤ 0` with equality only for `y = 0` on `[0, ϰ]`. -/
theorem psiK_negDef (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {y1 y2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) y1) (l2 : LipI (π - θ - ε) y2)
    (a2 : y2 0 = 0) (b2 : sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0) :
    PsiK θ ε y1 y2 ≤ 0 ∧
      (PsiK θ ε y1 y2 = 0 → ∀ t ∈ Icc 0 (π - θ - ε), y1 t = 0 ∧ y2 t = 0) := by
  have hκ : 0 < π - θ - ε := by linarith
  obtain ⟨lη1, lη2, z10, z20, z1k, z2k, hdec, hgap⟩ := decomp h0 h1 hε0.le hε1 l1 l2 a2 b2
  obtain ⟨hA, -, hB⟩ := endCost_coeffs h0 h1 hε0.le hε1
  have hB' := hB hε0
  set η1 := fun t => y1 t - ye1 θ ε y1 y2 t with hη1
  set η2 := fun t => y2 t - ye2 θ ε y1 y2 t with hη2
  have i1 : IntervalIntegrable (fun t => η1 t ^ 2) volume 0 (π - θ - ε) :=
    ((BM.of_lip lη1).pow 2).ii hκ.le
  have i2 : IntervalIntegrable (fun t => η2 t ^ 2) volume 0 (π - θ - ε) :=
    ((BM.of_lip lη2).pow 2).ii hκ.le
  have n1 : 0 ≤ ∫ t in (0 : ℝ)..(π - θ - ε), η1 t ^ 2 :=
    intervalIntegral.integral_nonneg hκ.le fun t _ => sq_nonneg _
  have n2 : 0 ≤ ∫ t in (0 : ℝ)..(π - θ - ε), η2 t ^ 2 :=
    intervalIntegral.integral_nonneg hκ.le fun t _ => sq_nonneg _
  have hsum : ∫ t in (0 : ℝ)..(π - θ - ε), (η1 t ^ 2 + η2 t ^ 2) =
      (∫ t in (0 : ℝ)..(π - θ - ε), η1 t ^ 2) + ∫ t in (0 : ℝ)..(π - θ - ε), η2 t ^ 2 :=
    intervalIntegral.integral_add i1 i2
  rw [hsum] at hgap
  have hc1 := mul_nonneg hA.le (sq_nonneg (x1K θ ε y1 y2 - y1 0))
  have hc2 := mul_nonneg hB'.le (sq_nonneg (x1K θ ε y1 y2 + y1 0))
  have hcost : endCost θ ε (y1 0) (x1K θ ε y1 y2) =
      sin θ * cos (ε / 2) / 4 * (N1K θ ε / (D1K θ ε * cos (gbarII θ ε))) *
          (x1K θ ε y1 y2 - y1 0) ^ 2 +
        sin θ * sin (ε / 2) / 4 * (N2K θ ε / (D2K θ ε * sin (gbarII θ ε))) *
          (x1K θ ε y1 y2 + y1 0) ^ 2 := rfl
  refine ⟨by rw [hdec, hcost]; linarith, fun hz => ?_⟩
  rw [hdec, hcost] at hz
  have hI1 : ∫ t in (0 : ℝ)..(π - θ - ε), η1 t ^ 2 ≤ 0 := by linarith
  have hI2 : ∫ t in (0 : ℝ)..(π - θ - ε), η2 t ^ 2 ≤ 0 := by linarith
  have hm : (x1K θ ε y1 y2 - y1 0) ^ 2 = 0 := by
    have : sin θ * cos (ε / 2) / 4 * (N1K θ ε / (D1K θ ε * cos (gbarII θ ε))) *
        (x1K θ ε y1 y2 - y1 0) ^ 2 = 0 := le_antisymm (by linarith) hc1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hA.ne'
    · exact h
  have hp : (x1K θ ε y1 y2 + y1 0) ^ 2 = 0 := by
    have : sin θ * sin (ε / 2) / 4 * (N2K θ ε / (D2K θ ε * sin (gbarII θ ε))) *
        (x1K θ ε y1 y2 + y1 0) ^ 2 = 0 := le_antisymm (by linarith) hc2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hB'.ne'
    · exact h
  have hm0 : x1K θ ε y1 y2 - y1 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 hm
  have hp0 : x1K θ ε y1 y2 + y1 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 hp
  have hx0 : y1 0 = 0 := by linarith
  have hx1 : x1K θ ε y1 y2 = 0 := by linarith
  have e1 := eq_zero_of_integral_sq hκ lη1 z10 z1k hI1
  have e2 := eq_zero_of_integral_sq hκ lη2 z20 z2k hI2
  intro t ht
  have k1 := e1 t ht
  have k2 := e2 t ht
  simp only [hη1, hη2, ye1, ye2, hx0, hx1, (YK_zero θ ε t).1, (YK_zero θ ε t).2, sub_zero] at k1 k2
  exact ⟨k1, k2⟩

/-! ## The full turn -/

/-- At `ε = 0`, `Ψ_ϰ` is `Ψ` of (17.16): `Ψ_γ = Ψ`. -/
theorem psiK_zero (h0 : π / 2 < θ) (h1 : θ < π) (y1 y2 : ℝ → ℝ) :
    PsiK θ 0 y1 y2 = Psi θ y1 y2 := by
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  have hg : gbarII θ 0 = π - θ := by simp [gbarII]
  rw [PsiK, Psi, tipCost, hg, cos_pi_sub, abs_of_neg hc]
  simp only [sub_zero, zero_div, cos_zero, sin_zero, mul_one, mul_zero, zero_mul]
  ring

/-- At `ε = 0`: `D₁ = D`, `N₁ = N` with `(2 + c) N = Ξ`, and `cos γ̄ = |c|`. -/
theorem coeffs_zero (h0 : π / 2 < θ) (h1 : θ < π) :
    D1K θ 0 = Dc θ ∧ N1K θ 0 = Nc θ ∧ (2 + cos θ) * Nc θ = Paper.L1423.xi θ ∧
      cos (gbarII θ 0) = |cos θ| := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  have hX : XkII θ 0 = Teardrop.X θ := by rw [XkII, ← h.ν_mul_half_gamma]; ring
  have hg : gbarII θ 0 = π - θ := by simp [gbarII]
  have hχ := h.χ_pos.ne'
  have hσ := Teardrop.sigmaHat_mul_χ θ
  refine ⟨?_, ?_, ?_, by rw [hg, cos_pi_sub, abs_of_neg hc]⟩
  · rw [D1K, FpK, GpK, hX, hg, cos_pi_sub, Dc]; simp; ring
  · rw [N1K, D1K, FpK, GpK, hX, hg, cos_pi_sub, Nc]; simp; ring
  · rw [Nc, Paper.L1423.xi]
    field_simp
    linear_combination (-(1 + 2 * cos θ) * sin (Teardrop.X θ)) * hσ

/-- `Ξ = 2 s (2 + c) Φ₊ ℓ` (Lemma 14.2.3), with `ℓ = s ϱ_A(0)` the length of a horizontal edge
of the teardrop (`Teardrop.edgeLength`). -/
theorem xi_eq (h0 : π / 2 < θ) (h1 : θ < π) :
    Paper.L1423.xi θ = 2 * sin θ * (2 + cos θ) * Paper.L1423.phiP θ * Teardrop.edgeLength θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have e := Paper.L1423.two_sin_sq_ρA_zero h
  have hΦ : 0 < Paper.L1423.phiP θ := h.Φ_pos
  have h2 := Teardrop.two_add_cos_pos θ
  rw [eq_div_iff (by positivity)] at e
  rw [Teardrop.edgeLength, ← e]
  ring

/-- **Theorem 17.7.3**, full turn (`ε = 0`), (17.22): for `y ∈ 𝒴` with `λ = y₁(γ) − y₁(0)` and
`η = y − y_e`, `Ψ(η) − Ψ(y) = s Ξ λ²/(4|c|(2 + c) D) = s² Φ₊ ℓ λ²/(2|c| D)`. -/
theorem full_turn_gap (h0 : π / 2 < θ) (h1 : θ < π) {y1 y2 : ℝ → ℝ}
    (l1 : LipI (π - θ) y1) (l2 : LipI (π - θ) y2) (a2 : y2 0 = 0) (b2 : y2 (π - θ) = 0) :
    Psi θ (fun t => y1 t - ye1 θ 0 y1 y2 t) (fun t => y2 t - ye2 θ 0 y1 y2 t) - Psi θ y1 y2 =
        sin θ * Paper.L1423.xi θ / (4 * |cos θ| * (2 + cos θ) * Dc θ) *
          (y1 (π - θ) - y1 0) ^ 2 ∧
      sin θ * Paper.L1423.xi θ / (4 * |cos θ| * (2 + cos θ) * Dc θ) =
        sin θ ^ 2 * Paper.L1423.phiP θ * Teardrop.edgeLength θ / (2 * |cos θ| * Dc θ) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hγ : 0 < π - θ := by linarith
  have l1' : LipI (π - θ - 0) y1 := by rwa [sub_zero]
  have l2' : LipI (π - θ - 0) y2 := by rwa [sub_zero]
  have b2' : sin 0 * y1 (π - θ - 0) + cos 0 * y2 (π - θ - 0) = 0 := by simp [b2]
  obtain ⟨-, -, -, -, -, -, hdec, -⟩ := decomp h0 h1 le_rfl hγ l1' l2' a2 b2'
  rw [psiK_zero h0 h1, psiK_zero h0 h1] at hdec
  obtain ⟨hD, hN, hNx, hcg⟩ := coeffs_zero h0 h1
  have hx1 : x1K θ 0 y1 y2 = y1 (π - θ) := by simp [x1K]
  have hD0 := Dc_pos h
  have h2 := Teardrop.two_add_cos_pos θ
  have hc : 0 < |cos θ| := abs_pos.2 (cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)).ne
  have hNe : Nc θ = Paper.L1423.xi θ / (2 + cos θ) := by
    rw [← hNx]; field_simp
  constructor
  · rw [hdec, endCost, hx1, hD, hN, hcg, hNe]
    simp only [zero_div, cos_zero, sin_zero, mul_zero, zero_mul, add_zero]
    field_simp
    ring
  · rw [xi_eq h0 h1]
    field_simp
    ring

/-- **Theorem 17.7.3**, full turn: the null space of `Ψ` on `𝒴` consists of the horizontal
translations, the constant curves `y ≡ (x₀, 0)`; moreover `Ψ ≤ 0`. -/
theorem psi_null (h0 : π / 2 < θ) (h1 : θ < π) {y1 y2 : ℝ → ℝ}
    (l1 : LipI (π - θ) y1) (l2 : LipI (π - θ) y2) (a2 : y2 0 = 0) (b2 : y2 (π - θ) = 0) :
    Psi θ y1 y2 ≤ 0 ∧
      (Psi θ y1 y2 = 0 ↔ ∃ x0 : ℝ, ∀ t ∈ Icc 0 (π - θ), y1 t = x0 ∧ y2 t = 0) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  obtain ⟨hle, heq⟩ := psi_nonpos h h0 l1 l2 a2 b2
  refine ⟨hle, ⟨fun hz => ⟨y1 0, heq hz⟩, fun ⟨x0, hx⟩ => ?_⟩⟩
  exact FullTurn.psi_eq_zero_of_const (by linarith) (fun t ht => (hx t ht).1)
    (fun t ht => (hx t ht).2)

/-- **Theorem 17.7.3**, full turn, for `Q₂`: on `H₀`, `Q₂ ≤ 0`, and `Q₂(L) = 0` exactly for the
horizontal translations `(a, b) = x₀ (sin(γ − t), sin t)` (on `[0, γ]`). -/
theorem Q2_null (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc 0 (π - θ))) (hb : ContDiffOn ℝ 2 b (Icc 0 (π - θ)))
    (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) :
    L1753.Q2 θ a b ≤ 0 ∧ (L1753.Q2 θ a b = 0 ↔
      ∃ x0 : ℝ, ∀ t ∈ Icc 0 (π - θ), a t = x0 * sin (π - θ - t) ∧ b t = x0 * sin t) := by
  have hs0 : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1).ne'
  obtain ⟨a2, b2, l1, l2, hQ⟩ := L1753.Q2_eq_Psi h0 h1 ha hb haγ hb0
  obtain ⟨hle, hiff⟩ := psi_null h0 h1 l1 l2 a2 b2
  rw [hQ]
  refine ⟨hle, hiff.trans ⟨fun ⟨x0, hx⟩ => ⟨x0, fun t ht => ?_⟩, fun ⟨x0, hx⟩ => ⟨x0, fun t ht => ?_⟩⟩⟩
  · obtain ⟨E1, E2⟩ := hx t ht
    simp only [L1753.y1, L1753.y2] at E1 E2
    rw [div_eq_iff hs0] at E1 E2
    have hsub : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
      rw [← sin_sub]; ring_nf
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
    constructor
    · apply mul_right_cancel₀ hs0
      linear_combination sin (θ + t) * E1 - cos (θ + t) * E2 - a t * hsub
    · apply mul_right_cancel₀ hs0
      linear_combination sin t * E1 - cos t * E2 - b t * hsub
  · obtain ⟨E1, E2⟩ := hx t ht
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub] at E1
    simp only [L1753.y1, L1753.y2, E1, E2]
    have hsub : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
      rw [← sin_sub]; ring_nf
    constructor
    · rw [div_eq_iff hs0]; linear_combination x0 * hsub
    · rw [div_eq_iff hs0]; ring

/-- **Theorem 17.7.3 (Concavity for full and partial turns)**, as printed, for `π/2 < θ < π`:

1. for `0 ≤ ε < γ` (`0 < κ ≤ γ`) and `y ∈ 𝒴_κ`, `η = y − y_e` is Lipschitz and zero at both
   ends, (17.21) holds, and `Ψ_κ(η) ≤ −‖η‖²_{L²}/2`;
2. for a partial turn (`0 < ε < γ`), `Ψ_κ` is negative definite on `𝒴_κ`;
3. for a full turn, `Ψ_γ = Ψ`, (17.22) holds, and the null space of `Ψ` on `𝒴` consists of the
   constant curves `(x₀, 0)` (horizontal translations);
4. the null space of `Q₂` on `H₀` consists of the horizontal translations
   `(a, b) = x₀ (sin(γ − t), sin t)`. -/
theorem theorem1773 (h0 : π / 2 < θ) (h1 : θ < π) :
    (∀ ε : ℝ, 0 ≤ ε → ε < π - θ → ∀ y1 y2 : ℝ → ℝ, LipI (π - θ - ε) y1 →
      LipI (π - θ - ε) y2 → y2 0 = 0 →
      sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0 →
      LipI (π - θ - ε) (fun t => y1 t - ye1 θ ε y1 y2 t) ∧
      LipI (π - θ - ε) (fun t => y2 t - ye2 θ ε y1 y2 t) ∧
      y1 0 - ye1 θ ε y1 y2 0 = 0 ∧ y2 0 - ye2 θ ε y1 y2 0 = 0 ∧
      y1 (π - θ - ε) - ye1 θ ε y1 y2 (π - θ - ε) = 0 ∧
      y2 (π - θ - ε) - ye2 θ ε y1 y2 (π - θ - ε) = 0 ∧
      PsiK θ ε y1 y2 = PsiK θ ε (fun t => y1 t - ye1 θ ε y1 y2 t)
          (fun t => y2 t - ye2 θ ε y1 y2 t) - endCost θ ε (y1 0) (x1K θ ε y1 y2) ∧
      PsiK θ ε (fun t => y1 t - ye1 θ ε y1 y2 t) (fun t => y2 t - ye2 θ ε y1 y2 t) ≤
        -(1 / 2) * ∫ t in (0 : ℝ)..(π - θ - ε),
          ((y1 t - ye1 θ ε y1 y2 t) ^ 2 + (y2 t - ye2 θ ε y1 y2 t) ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ε < π - θ → ∀ y1 y2 : ℝ → ℝ, LipI (π - θ - ε) y1 →
      LipI (π - θ - ε) y2 → y2 0 = 0 →
      sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0 →
      PsiK θ ε y1 y2 ≤ 0 ∧
        (PsiK θ ε y1 y2 = 0 → ∀ t ∈ Icc 0 (π - θ - ε), y1 t = 0 ∧ y2 t = 0)) ∧
    (∀ y1 y2 : ℝ → ℝ, PsiK θ 0 y1 y2 = Psi θ y1 y2) ∧
    (∀ y1 y2 : ℝ → ℝ, LipI (π - θ) y1 → LipI (π - θ) y2 → y2 0 = 0 → y2 (π - θ) = 0 →
      Psi θ (fun t => y1 t - ye1 θ 0 y1 y2 t) (fun t => y2 t - ye2 θ 0 y1 y2 t) - Psi θ y1 y2 =
          sin θ * Paper.L1423.xi θ / (4 * |cos θ| * (2 + cos θ) * Dc θ) *
            (y1 (π - θ) - y1 0) ^ 2 ∧
        sin θ * Paper.L1423.xi θ / (4 * |cos θ| * (2 + cos θ) * Dc θ) =
          sin θ ^ 2 * Paper.L1423.phiP θ * Teardrop.edgeLength θ / (2 * |cos θ| * Dc θ) ∧
        Psi θ y1 y2 ≤ 0 ∧
        (Psi θ y1 y2 = 0 ↔ ∃ x0 : ℝ, ∀ t ∈ Icc 0 (π - θ), y1 t = x0 ∧ y2 t = 0)) ∧
    (∀ a b : ℝ → ℝ, ContDiffOn ℝ 2 a (Icc 0 (π - θ)) → ContDiffOn ℝ 2 b (Icc 0 (π - θ)) →
      a (π - θ) = 0 → b 0 = 0 →
      L1753.Q2 θ a b ≤ 0 ∧ (L1753.Q2 θ a b = 0 ↔
        ∃ x0 : ℝ, ∀ t ∈ Icc 0 (π - θ), a t = x0 * sin (π - θ - t) ∧ b t = x0 * sin t)) :=
  ⟨fun _ hε0 hε1 _ _ l1 l2 a2 b2 => decomp h0 h1 hε0 hε1 l1 l2 a2 b2,
    fun _ hε0 hε1 _ _ l1 l2 a2 b2 => psiK_negDef h0 h1 hε0 hε1 l1 l2 a2 b2,
    fun y1 y2 => psiK_zero h0 h1 y1 y2,
    fun _ _ l1 l2 a2 b2 => ⟨(full_turn_gap h0 h1 l1 l2 a2 b2).1,
      (full_turn_gap h0 h1 l1 l2 a2 b2).2, psi_null h0 h1 l1 l2 a2 b2⟩,
    fun _ _ ha hb haγ hb0 => Q2_null h0 h1 ha hb haγ hb0⟩

end AngledSofa.Obtuse.PartialQ.T1773
