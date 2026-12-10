import SofaProof.ObtuseFive.GSimpleRed
import SofaProof.ObtuseFive.SignsGerver

/-!
# Lemma 16.4.2 from the crossing test of Lemma A.2.1

The proof of Lemma 16.4.2 applies the crossing test of Lemma A.2.1 on the whole Gerver triangle
for `π/2 ≤ θ < θ₂`. Lemma A.2.1 assumes `u, v, h > 0` and three inequalities:
`s v P_κ > m 𝒱_T`, `u sin σ < v sin L` and `𝒱_D + (u/v) 𝒱_T < 0`. In the acute range the
signs `𝒱_T < 0` and `𝒱_D < 0` give the first and the third at once (`FivePhase.crossing_algebra`);
here we use the first and third inequalities themselves (`crossing_algebra_gen`).

We prove the remaining signs of the proof of Lemma A.2.1 at every Gerver root over `[π/2, θ₂)`:
* `P_κ > 0` (`slope_pos`), `u > 0` and `v > 0` (Lemma 16.1.1, `gerver_signs`);
* `m > 0`, `B_T > sin σ / 2 > 0`, `Im (e^{-iσ} B) ≤ 0` and `κ' > 0`, as in Step 5 of Section A.2.1.

What is left is `GerverCrossingTest`: `h > 0` and the three inequalities of Lemma A.2.1.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

/-- The algebra of Lemma A.2.1 with the first and third inequalities of the crossing test as
hypotheses (instead of the acute signs `𝒱_T < 0`, `𝒱_D < 0` of `crossing_algebra`). -/
theorem crossing_algebra_gen {s c b d h BT BN Td Nd M p n sσ sL : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hh : 0 < h) (hp : 0 < p) (hA : -b + Td * M / p < 0)
    (hV : (c * Td - s * Nd) + d / b * Td < 0) (hBT : 0 < BT) (hsσ : 0 < sσ)
    (hBD : (c * BT - s * BN) * sσ + BT * sL ≤ 0) (hproj : d * sσ < b * sL)
    (hκ : 0 < M * BT - b * n) :
    0 < ((h * (BN - Nd * n / p)) * (-b + Td * M / p) -
        (-(d + b * c) / s + Nd * M / p) * (h * (BT - Td * n / p))) / (-b + Td * M / p) := by
  have hden : 0 < b * p - M * Td := by
    have e : -b + Td * M / p = -(b * p - M * Td) / p := by field_simp; ring
    rw [e] at hA
    have := (div_neg_iff.mp hA)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  set κ' := h * (M * BT - b * n) / (b * p - M * Td) with hκ'
  have hκpos : 0 < κ' := div_pos (mul_pos hh hκ) hden
  have key : ((h * (BN - Nd * n / p)) * (-b + Td * M / p) -
        (-(d + b * c) / s + Nd * M / p) * (h * (BT - Td * n / p))) / (-b + Td * M / p) =
      -(h * ((c * BT - s * BN) + d / b * BT) + κ' * ((c * Td - s * Nd) + d / b * Td)) / s := by
    have hD := hden.ne'
    have hs' := hs.ne'
    have hb' := hb.ne'
    have hp' := hp.ne'
    have ha : -b + Td * M / p = -(b * p - M * Td) / p := by field_simp; ring
    have hk : (-b + Td * M / p) * κ' = -(h * (M * BT - b * n)) / p := by
      rw [ha, hκ']; field_simp
    rw [div_eq_iff hA.ne]
    have : -(h * ((c * BT - s * BN) + d / b * BT) + κ' * ((c * Td - s * Nd) + d / b * Td)) / s *
        (-b + Td * M / p) = -(h * ((c * BT - s * BN) + d / b * BT) * (-b + Td * M / p) +
          (-b + Td * M / p) * κ' * ((c * Td - s * Nd) + d / b * Td)) / s := by ring
    rw [this, hk]
    field_simp
    ring
  rw [key]
  have h1 : (c * BT - s * BN) + d / b * BT < 0 := by
    have e1 : (c * BT - s * BN) ≤ -(BT * sL) / sσ := by
      rw [le_div_iff₀ hsσ]; linarith
    have e2 : d / b * BT < BT * sL / sσ := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hb hsσ]; nlinarith
    have : -(BT * sL) / sσ = -(BT * sL / sσ) := by ring
    linarith
  have := mul_neg_of_pos_of_neg hh h1
  have := mul_neg_of_pos_of_neg hκpos hV
  exact div_pos (by linarith) hs

/-- **The crossing test on the Gerver triangle** (the hypotheses `h > 0` and (A.2.1) of
Lemma A.2.1, as verified in the proof of Lemma 16.4.2): at every Gerver root over `[π/2, θ₂)`,
* `h = 1 - F(ψ) > 0`;
* the projection `u sin σ < v sin L` (Lemma A.2.2, extended in the proof of Lemma 16.4.2);
* `s v P_κ > m 𝒱_T`, in the normalization `-b + 𝒱_T M / P < 0` of `crossing_algebra`;
* `𝒱_D + (u/v) 𝒱_T < 0`, with `𝒱_D = c 𝒱_T - s 𝒱_N`. -/
def GerverCrossingTest : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam →
    0 < hf θ φ ψ ∧
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) ∧
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 ∧
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0

/-- The residuals at a Gerver root: `d = dOf`, `N = T = 0`, `d > 0`, `b > 0`. -/
theorem gerver_root_facts {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    fI θ lam φ - tan (θ / 2) = dOf θ φ ψ ∧ NC θ φ ψ (dOf θ φ ψ) = 0 ∧
      TC θ φ ψ (dOf θ φ ψ) = 0 ∧ 0 < dOf θ φ ψ ∧ 0 < bOf θ φ ψ := by
  obtain ⟨hφ, hφψ, hψ, hM⟩ := hroot
  have hW := Ico_sub_W hθ
  have hs : sin θ ≠ 0 := (sin_pos_W hW).ne'
  have hθπ : θ < π := by linarith [hW.2, pi_pos]
  have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
  have hm : slopeP θ φ ψ ≠ 0 := by
    have := slope_pos (by linarith [pi_pos, hθ.1]) hθπ hφ hφψ hψ.le
    unfold slopeP; linarith
  have hd0 : fI θ lam φ - tan (θ / 2) = dOf θ φ ψ := by
    have hJ0 := sin_mul_junction_defect (φ := φ) (ψ := ψ) (lam := lam) hs
    rw [hM.1, sub_self, mul_zero] at hJ0
    unfold slopeP at hm
    rw [dOf, eq_div_iff hm]
    linarith
  have hroot : GerverTypeRoot θ φ ψ lam := ⟨hφ, hφψ, hψ, hM⟩
  have hmem : (θ, ((φ, ψ, lam) : ℝ × ℝ × ℝ)) ∈ ΩG := ⟨hφ, hφψ, hψ⟩
  have h0 := (obtuseTriple_iff_G hθ hmem).mp (Or.inl hroot)
  rw [phiG_eq_ΨG hs hsφ hφψ.le (by linarith)] at h0
  simp only [ΨG, σG, hd0, Prod.mk_eq_zero] at h0
  obtain ⟨-, e2, e3⟩ := h0
  have h1 := sin_sq_add_cos_sq θ
  have hN : NC θ φ ψ (dOf θ φ ψ) = 0 := by
    linear_combination sin θ * e2 + cos θ * e3 - NC θ φ ψ (dOf θ φ ψ) * h1
  have hT : TC θ φ ψ (dOf θ φ ψ) = 0 := by
    linear_combination -cos θ * e2 + sin θ * e3 - TC θ φ ψ (dOf θ φ ψ) * h1
  obtain ⟨hu, hv⟩ := gerver_signs hθ.1 (hθ.2.trans θ₂_lt_two_pi_div_three) hroot
  have hb : bOf θ φ ψ = gI θ lam φ - tan (θ / 2) := by
    rw [← hM.1, fIV_sub_tan_half hs, hd0, bOf]
  refine ⟨hd0, hN, hT, by rw [← hd0]; linarith, by rw [hb]; linarith⟩

/-- **`GerverSimple` (Lemma 16.4.2) from the crossing test.** -/
theorem gerverSimple_of_test (hT : GerverCrossingTest) : GerverSimple := by
  refine gerverSimple_of_jac2 fun θ hθ φ ψ lam hroot => ?_
  obtain ⟨hh, hproj, hA, hV⟩ := hT θ hθ φ ψ lam hroot
  obtain ⟨-, hN0, hT0, hd0, hb0⟩ := gerver_root_facts hθ hroot
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hW := Ico_sub_W hθ
  have hs : 0 < sin θ := sin_pos_W hW
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hθπ : θ < π := by linarith [hW.2, pi_pos]
  have hp : 0 < slopeP θ φ ψ := by
    have := slope_pos hθ0 hθπ hφ hφψ hψ.le
    unfold slopeP; linarith
  refine ⟨hp.ne', ?_⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hσ0 : 0 < sin (φ + ψ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcψ : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hBTσ : sin (φ + ψ) / 2 < BTf φ ψ := by
    have e : sin (φ + ψ) - sin (ψ - φ) = 2 * cos ψ * sin φ := by
      rw [sin_add, sin_sub]; ring
    have := mul_pos (mul_pos two_pos hcψ) hsφ
    rw [BTf]; linarith
  have hBT : 0 < BTf φ ψ := by linarith
  have hBD : (cos θ * BTf φ ψ - sin θ * BNf θ φ ψ) * sin (φ + ψ) +
      BTf φ ψ * sin (θ - (φ + ψ)) ≤ 0 := by
    have hs2ψ : exp (cos θ / sin θ * (ψ - φ)) * sin (φ + ψ) ≤ sin (2 * ψ) := by
      have := exp_mul_sin_le hθ0 hθπ (by linarith : 0 ≤ φ + ψ)
        (by linarith : φ + ψ ≤ 2 * ψ) (by linarith : 2 * ψ ≤ θ)
      have e2 : 2 * ψ - (φ + ψ) = ψ - φ := by ring
      rwa [e2] at this
    rw [BTf, BNf, BD_identity θ φ ψ]
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hs2ψ) hs.le
    linarith
  have hκ : 0 < Mf θ φ ψ * BTf φ ψ - bOf θ φ ψ * nf θ φ ψ := by
    have hL : 0 < sin (θ - φ - ψ) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hid := sin_mul_sin_identity θ φ ψ
    have hsψ := exp_mul_sin_le hθ0 hθπ hφ.le hφψ.le (by linarith)
    have h1 : sin θ * (exp (cos θ / sin θ * (ψ - φ)) * sin φ) < sin (θ - φ) * sin (φ + ψ) := by
      linarith only [mul_le_mul_of_nonneg_left hsψ hs.le, mul_pos hsφ hL, hid]
    have h2 : bOf θ φ ψ * sin (θ - φ) / sin θ * BTf φ ψ ≤ Mf θ φ ψ * BTf φ ψ := by
      refine mul_le_mul_of_nonneg_right ?_ hBT.le
      rw [Mf]
      exact div_le_div_of_nonneg_right (by linarith only [mul_pos hd0 hsφ]) hs.le
    have h3 : bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) <
        bOf θ φ ψ * sin (θ - φ) / sin θ * BTf φ ψ :=
      mul_lt_mul_of_pos_left hBTσ (div_pos (mul_pos hb0 hsχ) hs)
    have h4 : bOf θ φ ψ * nf θ φ ψ < bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) := by
      have h5 : exp (cos θ / sin θ * (ψ - φ)) * sin φ < sin (θ - φ) * sin (φ + ψ) / sin θ := by
        rw [lt_div_iff₀ hs]; linarith only [h1]
      have h6 := mul_lt_mul_of_pos_left h5 hb0
      have e3 : bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) =
          bOf θ φ ψ * (sin (θ - φ) * sin (φ + ψ) / sin θ) / 2 := by ring
      have e4 : bOf θ φ ψ * nf θ φ ψ =
          bOf θ φ ψ * (exp (cos θ / sin θ * (ψ - φ)) * sin φ) / 2 := by rw [nf]; ring
      rw [e3, e4]; linarith only [h6]
    linarith only [h2, h3, h4]
  have key := crossing_algebra_gen (s := sin θ) (c := cos θ) (n := nf θ φ ψ) (BN := BNf θ φ ψ)
    (Nd := NdOf θ φ ψ) (d := dOf θ φ ψ) hs hb0 hh hp hA hV hBT hσ0 hBD hproj hκ
  intro hJ
  unfold gJac2 gNφ gTφ gNψ gTψ at hJ
  rw [hN0, hT0] at hJ
  have hnum : (hf θ φ ψ * (BNf θ φ ψ - NdOf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ)) *
      (-bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ) -
      (-(dOf θ φ ψ + bOf θ φ ψ * cos θ) / sin θ + NdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ) *
        (hf θ φ ψ * (BTf φ ψ - TdOf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ)) = 0 := by
    linear_combination -hJ
  rw [hnum, zero_div] at key
  exact lt_irrefl 0 key

end AngledSofa.ObtuseFive
