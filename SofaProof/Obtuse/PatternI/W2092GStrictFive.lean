import SofaProof.Obtuse.PatternI.W2092GMain

/-!
# The strict apex inequalities on the five-phase range (`ApexStrict2092`)

For `π/2 < θ < θ₂` and the five-phase arm `f = armO θ` of `G_θ` we prove the two strict
inequalities of `ApexStrict2092`.

* **The half-width is positive** (Lemma 13.3.2, with `ℓ > 0` as verified in the proof of
  Theorem 13.5.4). By `c_β' = ρ_β v_β` (Lemma 13.2.4(a)) and `ρ_β = 0` on the last phase,
  `c_β₁(0) − c_β₁(θ) = ∫_0^{θ−φ} ρ_β cos t = ℓ`. Lemma 13.3.2 gives `ℓ = x₀ − c_β₁(0)`
  (`ObtuseMono.SliceHyp.ell_eq`). The `D`-tail stays left of the axis, `E_D₁(0) < x₀`
  (Lemma 13.3.6, `SigmaData.sideD`), and `E_D(0)` lies directly below `c_β(0)`. So `ℓ > 0`.
* **The apex lies below the ceiling**, `q₂(θ/2) < 1`. This is the strict form of the height
  bound in the proof of Theorem 13.5.4 (`OSetup.Q2_half_le_one`), from (P2a) `F(ψ) ≥ 1/2` and
  (P2b) `F(θ/2) < 1`.

## Main statements

* `ObtuseMono.SliceHyp.Cb1_self_eq`: `c_β₁(θ) = 2 c_β₁(0) − x₀`, that is `x₀ − 2ℓ`.
* `ObtuseMono.SliceHyp.halfWidth_pos`: `c_β₁(θ) < c_β₁(0)`.
* `FiveSofa.OSetup.Q2_half_lt_one`: `q₂(θ/2) < 1`.
* `apexStrict2092_of`: `ApexStrict2092` from the five-phase inputs.
-/

noncomputable section

namespace AngledSofa.ObtuseMono.SliceHyp

open Real Set FiveSofa

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

/-- **Lemma 13.3.2**: `c_β₁(θ) = x₀ − 2ℓ`, where `x₀ = M/2` and `x₀ − ℓ = c_β₁(0)`. -/
theorem Cb1_self_eq : Cb1 θ f θ = 2 * Cb1 θ f 0 - Mid θ f / 2 := by
  have hr := (S.Cb_rest ⟨S.χ_lt.le, le_rfl⟩).1
  have e := integral_eq_sub_off (F := Cb1 θ f) (F' := fun t => -(rhoB θ φ ψ f t * cos t))
    S.hB S.χ_pos.le (continuous_Cb1 S.hf).continuousOn
    (fun x hx hB => S.hasDerivAt_Cb1 ⟨hx.1, hx.2.trans S.χ_lt⟩ hB)
    (S.ii_rho_mul' continuous_cos S.mem0 S.memχ).neg
  rw [intervalIntegral.integral_neg] at e
  have hl := S.ell_eq
  linarith

/-- `c_β₁(0) = E_D₁(0) < x₀` (Lemma 13.3.6). -/
theorem Cb1_zero_lt_mid : Cb1 θ f 0 < Mid θ f / 2 := by
  have h := S.D.sideD 0 ⟨le_rfl, S.D.hψ.le⟩
  rw [S.Cb1_eq_ED1, sin_zero, sub_zero]
  exact h

/-- **The half-width is positive** (Lemma 13.3.2, Theorem 13.5.4): `c_β₁(θ) < c_β₁(0)`. -/
theorem halfWidth_pos : Cb1 θ f θ < Cb1 θ f 0 := by
  have h1 := S.Cb1_self_eq
  have h2 := S.Cb1_zero_lt_mid
  linarith

end AngledSofa.ObtuseMono.SliceHyp

namespace AngledSofa.FiveSofa.OSetup

open Real Set

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (S : OSetup θ φ ψ f)
include S

/-- **The apex lies below the ceiling** (proof of Theorem 13.5.4, (N1)): `q₂(θ/2) < 1`, from
(P2a) and (P2b). -/
theorem Q2_half_lt_one (hP2a : 1 / 2 ≤ Fa θ f ψ) (hP2b : Fa θ f (θ / 2) < 1) :
    Q2 θ f (θ / 2) < 1 := by
  have e := Q2_sub_ED2 (f := f) S.hs.ne' (θ / 2)
  have hE := S.ED2_le_half hP2a ⟨by linarith [S.h0], le_max_right _ _⟩
  have hG : Ga θ f (θ / 2) < 1 := by rw [S.Ga_m]; exact hP2b
  have hsn : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [S.h0])
    (by linarith [S.hπ, S.h0])
  have hθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hc1 := neg_one_le_cos (θ / 2)
  have hpy := sin_sq_add_cos_sq (θ / 2)
  have hcos : 0 ≤ cos (θ / 2) := (cos_pos_of_mem_Ioo ⟨by linarith [S.h0, pi_pos], S.m_lt⟩).le
  have : sin θ * Ga θ f (θ / 2) * sin (θ / 2) < sin θ * sin (θ / 2) := by
    have := mul_lt_mul_of_pos_left hG (mul_pos S.hs hsn)
    nlinarith
  have key : (1 - cos (θ / 2)) / 2 + sin θ * sin (θ / 2) ≤ 1 := by
    rw [hθ]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ cos (θ / 2) + 1)
      (sq_nonneg (2 * cos (θ / 2) - 1))]
  linarith

end AngledSofa.FiveSofa.OSetup

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.Obtuse

/-- **`ApexStrict2092`** (Lemma 13.3.2 and (N1) of Definition 13.3.4, verified in Theorem 13.5.4
for the five-phase family) from the five-phase inputs. -/
theorem apexStrict2092_of (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) : ApexStrict2092 := by
  intro θ h0 h2
  have hθ : θ ∈ Ioo (π / 2) θ₂ := ⟨h0, h2⟩
  obtain ⟨a, b, D⟩ := hσ θ h0 h2
  have SH := ObtuseMono.sliceHyp_branch po hfv hθ D
  have OS := ObtuseMono.oSetup_branch po hfv hθ
  have hV := hfv θ hθ _ (ObtuseMono.obtuseTriple_branch po hθ)
  exact ⟨SH.halfWidth_pos, OS.Q2_half_lt_one hV.P2a hV.P2b⟩

end AngledSofa.Obtuse.PatternI
