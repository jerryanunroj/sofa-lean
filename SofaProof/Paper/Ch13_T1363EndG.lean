import SofaProof.ObtuseFive.GSimpleFinal
import SofaProof.ObtuseFive.Theta2None1

/-!
# Theorem 13.6.3(d): Lemma 16.4.2 on the closed interval `[π/2, θ₂]`

Copies, with `[π/2, θ₂)` replaced by `[π/2, θ₂]`, of the proof of Lemma 16.4.2 (simplicity of the
Gerver-type roots, `ObtuseFive.gerverSimple`). The original proofs use `θ < θ₂` only through
`θ ≤ θ₂`. Each copied declaration carries the suffix `_icc`.
-/

noncomputable section




-- copied from SofaProof/ObtuseFive/LocalBranchRed.lean (AngledSofa.ObtuseFive.GerverSimple)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **Lemma 16.4.2 (simplicity on the full Gerver triangle)**: at every Gerver root over
`[π/2, θ₂)` the partial Jacobian of the Gerver system in `(φ, ψ, λ)` has nonzero determinant. -/
def GerverSimple_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ c : E3, GerverTypeRoot θ c.1 c.2.1 c.2.2 →
    LinearMap.det (partialC PhiG (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/LocalBranchRed.lean (AngledSofa.ObtuseFive.Ico_sub_W)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



theorem Ico_sub_W_icc {θ : ℝ} (h : θ ∈ Icc (π / 2) θ₂) : θ ∈ AngW :=
  ⟨by linarith [pi_pos, h.1], h.2.trans_lt θ₂_lt_two_pi_div_three⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/LocalBranchRed.lean (AngledSofa.ObtuseFive.obtuseTriple_iff_G)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



theorem obtuseTriple_iff_G_icc {θ : ℝ} {c : E3} (hθ : θ ∈ Icc (π / 2) θ₂) (hc : (θ, c) ∈ ΩG) :
    obtuseTriple θ c ↔ PhiG (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hφψ, hψ⟩ := hc
  simp only at hφ hφψ hψ
  have hπ : θ < π := hθ.2.trans_lt θ₂_lt_pi'
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hπ).ne'
  rw [phiG_eq_zero_iff]
  constructor
  · rintro (⟨-, -, -, hJ, hM⟩ | ⟨-, h1, -⟩)
    · have hm := (matching_iff hs (by linarith)
        (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM
      obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
      exact ⟨sub_eq_zero.mpr hJ, e1 ▸ hm.1, e2 ▸ hm.2⟩
    · exact absurd h1 (not_le.mpr hψ)
  · rintro ⟨hJ0, hI, hR⟩
    have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := sub_eq_zero.mp hJ0
    obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
    refine Or.inl ⟨hφ, hφψ, hψ, hJ, (matching_iff hs (by linarith)
      (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mpr ⟨e1 ▸ hI, e2 ▸ hR⟩⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleRed.lean (AngledSofa.ObtuseFive.gerverSimple_of_jac2)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology MeasureTheory AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **`GerverSimple_icc` (Lemma 16.4.2) from the plane Jacobian**: it suffices that at every
Gerver root over `[π/2, θ₂)` the continuity equation is nondegenerate and the Jacobian of
`(N, T)` in `(φ, ψ)` along it is nonsingular. -/
theorem gerverSimple_of_jac2_icc (h : ∀ θ ∈ Icc (π / 2) θ₂, ∀ φ ψ lam : ℝ,
    GerverTypeRoot θ φ ψ lam → slopeP θ φ ψ ≠ 0 ∧ gJac2 θ φ ψ ≠ 0) : GerverSimple_icc := by
  intro θ hθ c hc
  obtain ⟨hm, hJ⟩ := h θ hθ c.1 c.2.1 c.2.2 hc
  exact det_ne_zero_of_injective (partialC_PhiG_injective (Ico_sub_W_icc hθ) hc hm hJ)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTest.lean (AngledSofa.ObtuseFive.GerverCrossingTest)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase



/-- **The crossing test on the Gerver triangle** (the hypotheses `h > 0` and (A.2.1) of
Lemma A.2.1, as verified in the proof of Lemma 16.4.2): at every Gerver root over `[π/2, θ₂)`,
* `h = 1 - F(ψ) > 0`;
* the projection `u sin σ < v sin L` (Lemma A.2.2, extended in the proof of Lemma 16.4.2);
* `s v P_κ > m 𝒱_T`, in the normalization `-b + 𝒱_T M / P < 0` of `crossing_algebra`;
* `𝒱_D + (u/v) 𝒱_T < 0`, with `𝒱_D = c 𝒱_T - s 𝒱_N`. -/
def GerverCrossingTest_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam →
    0 < hf θ φ ψ ∧
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) ∧
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 ∧
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTest.lean (AngledSofa.ObtuseFive.gerver_root_facts)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase



/-- The residuals at a Gerver root: `d = dOf`, `N = T = 0`, `d > 0`, `b > 0`. -/
theorem gerver_root_facts_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    fI θ lam φ - tan (θ / 2) = dOf θ φ ψ ∧ NC θ φ ψ (dOf θ φ ψ) = 0 ∧
      TC θ φ ψ (dOf θ φ ψ) = 0 ∧ 0 < dOf θ φ ψ ∧ 0 < bOf θ φ ψ := by
  obtain ⟨hφ, hφψ, hψ, hM⟩ := hroot
  have hW := Ico_sub_W_icc hθ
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
  have h0 := (obtuseTriple_iff_G_icc hθ hmem).mp (Or.inl hroot)
  rw [phiG_eq_ΨG hs hsφ hφψ.le (by linarith)] at h0
  simp only [ΨG, σG, hd0, Prod.mk_eq_zero] at h0
  obtain ⟨-, e2, e3⟩ := h0
  have h1 := sin_sq_add_cos_sq θ
  have hN : NC θ φ ψ (dOf θ φ ψ) = 0 := by
    linear_combination sin θ * e2 + cos θ * e3 - NC θ φ ψ (dOf θ φ ψ) * h1
  have hT : TC θ φ ψ (dOf θ φ ψ) = 0 := by
    linear_combination -cos θ * e2 + sin θ * e3 - TC θ φ ψ (dOf θ φ ψ) * h1
  obtain ⟨hu, hv⟩ := gerver_signs hθ.1 (hθ.2.trans_lt θ₂_lt_two_pi_div_three) hroot
  have hb : bOf θ φ ψ = gI θ lam φ - tan (θ / 2) := by
    rw [← hM.1, fIV_sub_tan_half hs, hd0, bOf]
  refine ⟨hd0, hN, hT, by rw [← hd0]; linarith, by rw [hb]; linarith⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTest.lean (AngledSofa.ObtuseFive.gerverSimple_of_test)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase



/-- **`GerverSimple_icc` (Lemma 16.4.2) from the crossing test.** -/
theorem gerverSimple_of_test_icc (hT : GerverCrossingTest_icc) : GerverSimple_icc := by
  refine gerverSimple_of_jac2_icc fun θ hθ φ ψ lam hroot => ?_
  obtain ⟨hh, hproj, hA, hV⟩ := hT θ hθ φ ψ lam hroot
  obtain ⟨-, hN0, hT0, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hW := Ico_sub_W_icc hθ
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

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleH.lean (AngledSofa.ObtuseFive.gerver_h_pos)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **`h > 0` at every Gerver root over `[π/2, θ₂)`** (the hypothesis `h > 0` of Lemma A.2.1). -/
theorem gerver_h_pos_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : 0 < hf θ φ ψ := by
  obtain ⟨hd0, -, -, -, -⟩ := gerver_root_facts_icc hθ hroot
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hu, -⟩ := gerver_signs hθ.1 hθ₁ hroot
  obtain ⟨hφ, hφψ, hψ, hM⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hπ : θ < π := by linarith [pi_pos]
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨-, hI, -⟩ := (gerverTypeMatch_iff' hθ0 hπ hφ hφψ hψ).mp hM
  have hψb : ψ < θ - ψ := by linarith
  have hu' : 0 < fI θ lam φ - tan (θ / 2) := by linarith
  have hh : hf θ φ ψ = 1 - (fMid θ φ lam ψ - tan (θ / 2)) / sin θ := by
    rw [hf, ← hd0, fMid_sub_tan_half hs.ne', midArm]
  by_contra hneg
  rw [not_lt, hh] at hneg
  have hMa := wM_strictAnti (φ := φ) (lam := lam) hs (by linarith)
  have hIIa := wII_strictAntiOn (φ := φ) (lam := lam) hs hc1 hu'
  -- the value at the end `θ - ψ` is nonnegative
  have hend : 0 ≤ exp (cos θ / sin θ * ((θ - ψ) - φ)) *
      ((fMid θ φ lam (θ - (θ - ψ)) - tan (θ / 2)) / sin θ - 1) := by
    rw [sub_sub_cancel]
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hgψ : fMid θ φ lam (θ - ψ) = gII θ φ lam ψ := by
    have := fIV_reflect_sub_gII θ φ ψ lam ψ
    rw [hJ, sub_self, mul_zero, sub_eq_zero, fIV_self] at this
    exact this
  -- `G - 1 > 0` on `[φ, θ - ψ)`
  have hpos : ∀ t ∈ Ico φ (θ - ψ), 0 < armG θ φ ψ lam t - 1 := by
    intro t ht
    rcases lt_or_ge t ψ with htψ | htψ
    · have harm : armG θ φ ψ lam t = (gII θ φ lam t - tan (θ / 2)) / sin θ := by
        rw [armG, fivePhaseArm_of_IV (by linarith [ht.1]) (by linarith) (by linarith [ht.1])]
        have := fIV_reflect_sub_gII θ φ ψ lam t
        rw [hJ, sub_self, mul_zero, sub_eq_zero] at this
        rw [this]
      have h1' := hIIa (show t ∈ Ici φ from ht.1) (show ψ ∈ Ici φ from hφψ.le) htψ
      have h2 := hMa hψb
      simp only at h1' h2
      rw [sub_sub_cancel] at h2
      rw [hgψ] at h2
      have hw : 0 < exp (cos θ / sin θ * (t - φ)) *
          ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) := by
        rw [sub_sub_cancel] at hend
        linarith
      rw [harm]
      exact pos_of_mul_pos_right hw (exp_pos _).le
    · have harm : armG θ φ ψ lam t = (fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ := by
        rw [armG, fivePhaseArm_of_mid (by linarith [ht.2]) (by linarith)]
      have h2 := hMa ht.2
      simp only at h2
      have hw : 0 < exp (cos θ / sin θ * (t - φ)) *
          ((fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1) := by linarith
      rw [harm]
      exact pos_of_mul_pos_right hw (exp_pos _).le
  -- the sine moment would be positive
  have hcont : Continuous fun t => armG θ φ ψ lam t := by
    have := continuous_fivePhaseArm hφψ.le (by linarith) hJ
    unfold armG; fun_prop
  have : 0 < momentI θ φ ψ lam := by
    rw [momentI]
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun t ht => mul_pos (hpos t ⟨ht.1.le, ht.2⟩)
        (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))) (by linarith)
  linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleH.lean (AngledSofa.ObtuseFive.GerverCrossingTest')
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **The remaining test inequalities of Lemma A.2.1 at the Gerver roots** (the proof of
Lemma 16.4.2, first statement): the projection inequality `d sin σ < b sin L` (Lemma A.2.2),
the test `s v P_κ > m 𝒱_T` in the form `-b + T_d M / m < 0`, and `𝒱_D + (u/v) 𝒱_T < 0`.
The hypothesis `h > 0` is proved in `gerver_h_pos_icc`. -/
def GerverCrossingTest'_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam →
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) ∧
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 ∧
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleH.lean (AngledSofa.ObtuseFive.gerverCrossingTest_of)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



theorem gerverCrossingTest_of_icc (h : GerverCrossingTest'_icc) : GerverCrossingTest_icc :=
  fun θ hθ φ ψ lam hroot => ⟨gerver_h_pos_icc hθ hroot, h θ hθ φ ψ lam hroot⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleH.lean (AngledSofa.ObtuseFive.gerverSimple_of_test')
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- Lemma 16.4.2, first statement, from the three remaining test inequalities. -/
theorem gerverSimple_of_test'_icc (h : GerverCrossingTest'_icc) : GerverSimple_icc :=
  gerverSimple_of_test_icc (gerverCrossingTest_of_icc h)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleProj.lean (AngledSofa.ObtuseFive.gerver_projection)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **The projection inequality at every Gerver root over `[π/2, θ₂)`** (the middle inequality
of Lemma A.2.1, checked via Lemma A.2.2 in the proof of Lemma 16.4.2). -/
theorem gerver_projection_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) := by
  obtain ⟨-, hNC, hTC, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  have hh := gerver_h_pos_icc hθ hroot
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hπ : θ < π := by linarith [pi_pos]
  have h21 : θ < 2.1 := by linarith [pi_lt_d2]
  have hψ' : ψ < θ - ψ := by linarith
  set d := dOf θ φ ψ
  set b := bOf θ φ ψ with hbdef
  have hmid : midArm θ φ d ψ < sin θ := by
    rw [hf, sub_pos, div_lt_one hs] at hh; exact hh
  have hT : Tres θ φ ψ = 0 := by
    rw [Tres, Tgen_eq_TC hs.ne' hφψ.le hψ'.le]; exact hTC
  have hN : Nres θ φ ψ = 0 := by
    rw [Nres, Ngen_eq_NC hs.ne' hφψ.le hψ'.le]; exact hNC
  have hP := proj_TN θ φ ψ
  rw [hT, hN, mul_zero, mul_zero, sub_zero] at hP
  set L := θ - (φ + ψ) with hL
  have hbound := Fx_le_v_add_one hs hc1 hc0 h21 hφ hφψ hψ' hd0.le hmid
  set v := b / sin θ with hv
  have hF := continuous_Fx θ φ ψ d
  have hle : (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x - ψ)) ≤
      ∫ x in ψ..θ - φ, v * sin (x - ψ) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have h1 := hbound x hx
    have h2 : 0 ≤ sin (x - ψ) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
    have : Fx θ φ ψ d x - 1 ≤ v := by
      have : bOf θ φ ψ = d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ) := rfl
      rw [hv, hbdef, this]; linarith
    exact mul_le_mul_of_nonneg_right this h2
  have hconst : (∫ x in ψ..θ - φ, v * sin (x - ψ)) = v * (1 - cos L) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x => sin x), integral_sin, sub_self, cos_zero]
    rw [hL]; ring_nf
  rw [hconst] at hle
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLπ : L < π := by rw [hL]; linarith
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL0 hLπ
  have hcL : 0 < 1 + cos L := by
    nlinarith [sin_sq_add_cos_sq L, neg_one_le_cos L, cos_le_one L]
  have hsq : sin L ^ 2 = (1 - cos L) * (1 + cos L) := by nlinarith [sin_sq_add_cos_sq L]
  have hlt' : d * sin L ≤ v * (1 - cos L) := by linarith
  have h1 : d * sin L * (1 + cos L) ≤ v * sin L ^ 2 := by
    rw [hsq]; nlinarith
  have h2 : d * (1 + cos L) ≤ v * sin L := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h3 : d * sin θ * (1 + cos L) ≤ b * sin L := by
    have := mul_le_mul_of_nonneg_right h2 hs.le
    have e : v * sin L * sin θ = b * sin L := by rw [hv]; field_simp
    nlinarith
  have hσ : sin (φ + ψ) = sin θ * cos L - cos θ * sin L := by
    rw [hL, ← sin_sub]; ring_nf
  have h4 : d * sin (φ + ψ) < d * sin θ * (1 + cos L) := by
    rw [hσ]
    have hsL1 := sin_le_one L
    have h6 := mul_le_mul_of_nonneg_left hsL1 (neg_nonneg.mpr hc0)
    have : -cos θ * sin L < sin θ := by linarith
    have h5 := mul_lt_mul_of_pos_left this hd0
    linarith
  linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleArm.lean (AngledSofa.ObtuseFive.gerver_u_lt_v)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **`u < 1 < v` at every Gerver root over `[π/2, θ₂)`**: `d < s < b`. This gives the paper's
"`0 < u/v < 1`" in the proof of Lemma 16.4.2. -/
theorem gerver_u_lt_v_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : dOf θ φ ψ < sin θ ∧ sin θ < bOf θ φ ψ := by
  obtain ⟨-, hNC, hTC, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  have hh := gerver_h_pos_icc hθ hroot
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hψ' : ψ < θ - ψ := by linarith
  set d := dOf θ φ ψ
  have hmid : midArm θ φ d ψ < sin θ := by
    rw [hf, sub_pos, div_lt_one hs] at hh; exact hh
  refine ⟨?_, ?_⟩
  · have := midArm_lt_of_le hs (by linarith) hmid hφψ.le
    rwa [midArm, sub_self, mul_zero, exp_zero, one_mul, F0, linODE_self, add_zero] at this
  · by_contra hcon
    push Not at hcon
    have hT : Tres θ φ ψ = 0 := by
      rw [Tres, Tgen_eq_TC hs.ne' hφψ.le hψ'.le]; exact hTC
    have hN : Nres θ φ ψ = 0 := by
      rw [Nres, Ngen_eq_NC hs.ne' hφψ.le hψ'.le]; exact hNC
    have hP := proj_TN θ φ ψ
    rw [hT, hN, mul_zero, mul_zero, sub_zero] at hP
    set k := cos θ / sin θ with hk
    have hE3 := expmul_mono (k := k) (x₀ := ψ) (x₁ := θ - ψ)
      (fun x => hasDerivAt_F3 θ φ d x hs.ne') fun x _ => by
        rw [hk]
        have : cos θ / sin θ * (midArm θ φ d x / sin θ - 1) =
            (1 + cos θ * (midArm θ φ d x / sin θ)) / sin θ - (1 + cos θ) / sin θ := by
          field_simp; ring
        rw [this]
        have : 0 ≤ (1 + cos θ) / sin θ := div_nonneg (by linarith) hs.le
        linarith
    have hE4 := expmul_mono (k := k) (x₀ := θ - ψ) (x₁ := θ - φ)
      (fun x => hasDerivAt_F4 θ φ ψ d x hs.ne') fun x hx => by
        rw [hk]
        have hG : 0 ≤ midArm θ φ d (θ - x) / sin θ :=
          div_nonneg (midArm_nonneg hd0.le (by linarith [hx.2])) hs.le
        set F := (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ
        have : cos θ / sin θ * (F - 1) =
            (cos θ * F + (1 + midArm θ φ d (θ - x) / sin θ) / 2) / sin θ -
              ((1 + midArm θ φ d (θ - x) / sin θ) / 2 + cos θ) / sin θ := by
          field_simp; ring
        rw [this]
        have : 0 ≤ ((1 + midArm θ φ d (θ - x) / sin θ) / 2 + cos θ) / sin θ :=
          div_nonneg (by linarith) hs.le
        linarith
    -- `F ≤ 1` on `[ψ, χ]`
    have hχ : Fx θ φ ψ d (θ - φ) ≤ 1 := by
      rw [Fx_of_ge (by linarith), div_le_one hs]; exact hcon
    have h34 : midArm θ φ d (θ - ψ) / sin θ =
        (d * Bcoef θ φ ψ (θ - ψ) + Ccoef θ φ ψ (θ - ψ)) / sin θ := by
      rw [← Fx_of_le le_rfl, ← Fx_of_ge le_rfl]
    have hle : ∀ x ∈ Icc ψ (θ - φ), Fx θ φ ψ d x - 1 ≤ 0 := by
      have h4 : ∀ x ∈ Icc (θ - ψ) (θ - φ), Fx θ φ ψ d x - 1 ≤ 0 := by
        intro x hx
        have := hE4 hx ⟨by linarith, le_rfl⟩ hx.2
        simp only at this
        rw [Fx_of_ge (by linarith)] at hχ
        rw [Fx_of_ge hx.1]
        have he := exp_pos (-(k * x))
        have : exp (-(k * (θ - φ))) * ((d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) /
            sin θ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
        by_contra hc'
        push Not at hc'
        have := mul_pos he hc'
        linarith
      intro x hx
      rcases le_total x (θ - ψ) with h | h
      · have := hE3 ⟨hx.1, h⟩ ⟨by linarith, le_rfl⟩ h
        simp only at this
        have h4' := h4 (θ - ψ) ⟨le_rfl, by linarith⟩
        rw [Fx_of_ge le_rfl, ← h34] at h4'
        rw [Fx_of_le h]
        have he := exp_pos (-(k * x))
        have : exp (-(k * (θ - ψ))) * (midArm θ φ d (θ - ψ) / sin θ - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h4'
        by_contra hc'
        push Not at hc'
        have := mul_pos he hc'
        linarith
      · exact h4 x ⟨h, hx.2⟩
    have hF := continuous_Fx θ φ ψ d
    have hint : (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x - ψ)) ≤ 0 := by
      have := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun x => (Fx θ φ ψ d x - 1) * sin (x - ψ)) (g := fun _ => (0 : ℝ))
        (show ψ ≤ θ - φ by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _) fun x hx =>
          mul_nonpos_of_nonpos_of_nonneg (hle x hx)
            (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos]))
      simpa using this
    have hsL : 0 < sin (θ - (φ + ψ)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have := mul_pos hd0 hsL
    linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTestA.lean (AngledSofa.ObtuseFive.trig_θ₂)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- `s > 0.9367` and `cos (θ/2) > 0.57` on `[π/2, θ₂)`, from `θ₂ < arccos (-7/20)`. -/
theorem trig_θ₂_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    0.9367 < sin θ ∧ 0.57 < cos (θ / 2) ∧ -(7 / 20) < cos θ ∧ cos θ ≤ 0 := by
  have hc := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hs86, -, -, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hsc := sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, by linarith, hc0⟩
  · nlinarith
  · have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
      have := cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this
    have hpos : 0 < cos (θ / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos]⟩
    nlinarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTestA.lean (AngledSofa.ObtuseFive.trig_testA)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **The trigonometric estimate behind `s v P_κ > m 𝒱_T`** (proof of Lemma 16.4.2): with
`ω = θ - 2φ`, `(3/(2s)) (1 - s) sin ω < sin χ - sin φ (1 + (ψ - φ)/(2s))`. -/
theorem trig_testA_icc {θ φ ψ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ < θ / 2) :
    3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) <
      sin (θ - φ) - sin φ * (1 + (ψ - φ) / (2 * sin θ)) := by
  obtain ⟨hs, hch, -, -⟩ := trig_θ₂_icc hθ
  have hs0 : 0 < sin θ := by linarith
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  set ε := θ / 2 - φ with hε
  have hε0 : 0 < ε := by linarith
  have hεπ : ε ≤ π / 2 := by linarith [pi_pos]
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hdiff : sin (θ - φ) - sin φ = 2 * cos (θ / 2) * sin ε := by
    have e1 : θ - φ = θ / 2 + ε := by rw [hε]; ring
    have e2 : φ = θ / 2 - ε := by rw [hε]; ring
    have h1 : sin (θ - φ) = sin (θ / 2) * cos ε + cos (θ / 2) * sin ε := by
      rw [e1, sin_add]
    have h2 : sin φ = sin (θ / 2) * cos ε - cos (θ / 2) * sin ε := by
      rw [← sin_sub, ← e2]
    rw [h1, h2]; ring
  have hω : sin (θ - 2 * φ) ≤ 2 * sin ε := by
    have : θ - 2 * φ = 2 * ε := by rw [hε]; ring
    rw [this, sin_two_mul]
    have := cos_le_one ε
    nlinarith
  have hω0 : 0 ≤ sin (θ - 2 * φ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hjordan := mul_le_sin hε0.le hεπ
  have hεle : ε ≤ π / 2 * sin ε := by
    have hpi := pi_pos
    have : 2 / π * ε * (π / 2) = ε := by field_simp
    nlinarith
  have hsφ0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_pos])
  have hsφ1 := sin_le_one φ
  have hℓ : sin φ * (ψ - φ) < ε := by
    have : sin φ * (ψ - φ) ≤ ψ - φ := by nlinarith
    linarith
  -- multiply through by `2 s`
  have key : 3 * ((1 - sin θ) * sin (θ - 2 * φ)) <
      2 * sin θ * (sin (θ - φ) - sin φ) - sin φ * (ψ - φ) := by
    rw [hdiff]
    have h1 : 3 * ((1 - sin θ) * sin (θ - 2 * φ)) ≤ 6 * (1 - sin θ) * sin ε := by
      have : 0 ≤ 1 - sin θ := by linarith [sin_le_one θ]
      nlinarith
    have h2 : 4 * 0.57 * sin θ * sin ε ≤ 2 * sin θ * (2 * cos (θ / 2) * sin ε) := by
      have := mul_pos hs0 hsε
      nlinarith
    have hpi := pi_lt_d2
    have h3 : 6 * (1 - sin θ) * sin ε + π / 2 * sin ε < 4 * 0.57 * sin θ * sin ε := by
      have : 6 * (1 - sin θ) + π / 2 < 4 * 0.57 * sin θ := by linarith
      nlinarith
    linarith
  have e : sin (θ - φ) - sin φ * (1 + (ψ - φ) / (2 * sin θ)) =
      (2 * sin θ * (sin (θ - φ) - sin φ) - sin φ * (ψ - φ)) / (2 * sin θ) := by
    field_simp; ring
  rw [e, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTestA.lean (AngledSofa.ObtuseFive.gerver_d_sin_lt)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- `u sin φ < v`: `d sin φ < b`, from the projection inequality and
`sin χ sin σ = s sin ψ + sin φ sin L`. -/
theorem gerver_d_sin_lt_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : dOf θ φ ψ * sin φ < bOf θ φ ψ := by
  have hP := gerver_projection_icc hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith [(trig_θ₂_icc hθ).1]
  have hid := sin_mul_sin_identity θ φ ψ
  have hsψ : 0 < sin ψ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsσ : 0 < sin (φ + ψ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsL : 0 < sin (θ - (φ + ψ)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hχ1 := sin_le_one (θ - φ)
  have e : θ - φ - ψ = θ - (φ + ψ) := by ring
  rw [e] at hid
  have h1 : sin φ * sin (θ - (φ + ψ)) < sin (φ + ψ) := by
    have := mul_pos hs hsψ
    nlinarith
  by_contra hcon
  push Not at hcon
  have h2 : bOf θ φ ψ * sin (θ - (φ + ψ)) ≤ dOf θ φ ψ * sin φ * sin (θ - (φ + ψ)) :=
    mul_le_mul_of_nonneg_right hcon hsL.le
  have h3 : dOf θ φ ψ * (sin φ * sin (θ - (φ + ψ))) < dOf θ φ ψ * sin (φ + ψ) :=
    mul_lt_mul_of_pos_left h1 hd0
  nlinarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTestA.lean (AngledSofa.ObtuseFive.gerver_testA)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **The first test inequality of Lemma A.2.1 at every Gerver root over `[π/2, θ₂)`**:
`s v P_κ > m 𝒱_T`, in Lean normalization `-b + T_d M / p < 0` (proof of Lemma 16.4.2). -/
theorem gerver_testA_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 := by
  have hdsin := gerver_d_sin_lt_icc hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  obtain ⟨hs9, -, -, hc0⟩ := trig_θ₂_icc hθ
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsχ1 := sin_le_one (θ - φ)
  have hslope := slopeP_ge hs hc0 hsφ.le hφψ.le (by linarith)
  have htrig := trig_testA_icc hθ hφ hφψ hψ
  have hTd := TdOf_le hs hφ.le hφψ.le (by linarith [pi_pos])
  have hω1 := sin_le_one (θ - 2 * φ)
  have hω0 : 0 ≤ sin (θ - 2 * φ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hTd' : TdOf θ φ ψ ≤ (1 - sin θ) * sin (θ - 2 * φ) := by nlinarith
  have hτ0 : 0 ≤ (1 - sin θ) * sin (θ - 2 * φ) :=
    mul_nonneg (by linarith [sin_le_one θ]) hω0
  have hM0 : 0 ≤ Mf θ φ ψ := by
    unfold Mf; positivity
  have hM : Mf θ φ ψ ≤ 3 * bOf θ φ ψ / (2 * sin θ) := by
    unfold Mf
    rw [div_le_div_iff₀ hs (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsχ1 hb0.le
    have h2 : dOf θ φ ψ * sin φ + 2 * (bOf θ φ ψ * sin (θ - φ)) ≤ 3 * bOf θ φ ψ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    nlinarith
  have hp : 3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) < slopeP θ φ ψ := by linarith
  have hp0 : 0 < slopeP θ φ ψ := by
    have : 0 ≤ 3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) := by positivity
    linarith
  have h1 : TdOf θ φ ψ * Mf θ φ ψ ≤ (1 - sin θ) * sin (θ - 2 * φ) * Mf θ φ ψ :=
    mul_le_mul_of_nonneg_right hTd' hM0
  have h2 : (1 - sin θ) * sin (θ - 2 * φ) * Mf θ φ ψ ≤
      (1 - sin θ) * sin (θ - 2 * φ) * (3 * bOf θ φ ψ / (2 * sin θ)) :=
    mul_le_mul_of_nonneg_left hM hτ0
  have h3 : (1 - sin θ) * sin (θ - 2 * φ) * (3 * bOf θ φ ψ / (2 * sin θ)) =
      bOf θ φ ψ * (3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ))) := by ring
  have h4 := mul_lt_mul_of_pos_left hp hb0
  have : TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < bOf θ φ ψ := by
    rw [div_lt_iff₀ hp0]; linarith
  linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleTestV.lean (AngledSofa.ObtuseFive.gerver_testV)
namespace AngledSofa.ObtuseFive
section
open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase



/-- **The last test inequality of Lemma A.2.1 at every Gerver root over `[π/2, θ₂)`**:
`𝒱_D + (u/v) 𝒱_T < 0` (proof of Lemma 16.4.2). -/
theorem gerver_testV_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0 := by
  obtain ⟨hu1, hv1⟩ := gerver_u_lt_v_icc hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts_icc hθ hroot
  obtain ⟨hs9, hch, hc35, hc0⟩ := trig_θ₂_icc hθ
  have hθ₁ := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith
  have hψ' : ψ ≤ θ - ψ := by linarith
  set q : ℝ → ℝ := fun x => Fx θ φ ψ 1 x - Fx θ φ ψ 0 x with hq
  have hqc : Continuous q := continuous_qd θ φ ψ
  set P := 1 + (ψ - φ) / (2 * sin θ) with hP
  have hqb : ∀ x ∈ Icc ψ (θ - φ), 0 < q x ∧ q x ≤ P / sin θ := fun x hx =>
    qd_bounds hs hc0 hφψ.le (by linarith) hx.1 hx.2
  have hTd := TdOf_eq_integral hs.ne' hφψ.le hψ'
  have hNd := NdOf_eq_integral hs.ne' hφψ.le hψ'
  set Is := ∫ x in ψ..θ - φ, q x * sin (x + φ) with hIs
  set Ic := ∫ x in ψ..θ - φ, q x * cos (x + φ) with hIc
  set J := ∫ x in ψ..θ - φ, q x * sin (θ - φ - x) with hJ
  have hJe : J = sin θ * Ic - cos θ * Is := by
    rw [hJ, hIc, hIs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show θ - φ - x = θ - (x + φ) by ring, sin_sub]; ring
  have hVD : cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ = -J := by
    rw [hTd, hNd, hJe]; ring
  -- `𝒱_D < 0`
  have hJpos : 0 < J := by
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => mul_pos (hqb x ⟨hx.1.le, hx.2.le⟩).1
        (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos]))) (by linarith)
  -- `𝒱_T + 𝒱_D < 0`
  set w : ℝ → ℝ := fun x => sin (x + φ) - sin (θ - φ - x) with hw
  have hwc : Continuous w := by fun_prop
  have hw_eq : ∀ x, w x = 2 * cos (θ / 2) * sin (x + φ - θ / 2) := by
    intro x
    have e1 : sin (x + φ) = sin (θ / 2) * cos (x + φ - θ / 2) + cos (θ / 2) * sin (x + φ - θ / 2) := by
      rw [← sin_add]; congr 1; ring
    have e2 : sin (θ - φ - x) = sin (θ / 2) * cos (x + φ - θ / 2) - cos (θ / 2) * sin (x + φ - θ / 2) := by
      rw [← sin_sub]; congr 1; ring
    simp only [hw]; rw [e1, e2]; ring
  have hsum : TdOf θ φ ψ + (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) =
      (∫ x in ψ..θ - φ, q x * w x) - sin θ := by
    rw [hVD, hTd]
    have : (∫ x in ψ..θ - φ, q x * w x) = Is - J := by
      rw [hIs, hJ, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hw]; ring
    rw [this]; ring
  -- split at `m = max ψ (θ/2 - φ)`
  set m := max ψ (θ / 2 - φ) with hm
  have hm1 : ψ ≤ m := le_max_left _ _
  have hm2 : θ / 2 - φ ≤ m := le_max_right _ _
  have hm3 : m ≤ θ - φ := max_le (by linarith) (by linarith)
  have hsplit : (∫ x in ψ..θ - φ, q x * w x) =
      (∫ x in ψ..m, q x * w x) + ∫ x in m..θ - φ, q x * w x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hcθ : 0 < cos (θ / 2) := by linarith
  have hfirst : (∫ x in ψ..m, q x * w x) ≤ 0 := by
    rcases le_total ψ (θ / 2 - φ) with h | h
    · have hm' : m = θ / 2 - φ := max_eq_right h
      have := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => q x * w x)
        (g := fun _ => (0 : ℝ)) hm1 (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _) fun x hx => by
          have hq0 := (hqb x ⟨hx.1, by linarith [hx.2]⟩).1
          have : w x ≤ 0 := by
            rw [hw_eq]
            have : sin (x + φ - θ / 2) ≤ 0 :=
              sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
            nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos hq0.le this
      simpa using this
    · have hm' : m = ψ := max_eq_left h
      rw [hm', intervalIntegral.integral_same]
  have hsecond : (∫ x in m..θ - φ, q x * w x) ≤ P / sin θ * (1 / 2) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => q x * w x)
      (g := fun x => P / sin θ * w x) hm3 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
        have hqx := hqb x ⟨by linarith [hx.1], hx.2⟩
        have : 0 ≤ w x := by
          rw [hw_eq]
          have : 0 ≤ sin (x + φ - θ / 2) :=
            sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
          positivity
        exact mul_le_mul_of_nonneg_right hqx.2 this
    have h2 : (∫ x in m..θ - φ, P / sin θ * w x) = P / sin θ * ∫ x in m..θ - φ, w x :=
      intervalIntegral.integral_const_mul _ _
    have h3 : (∫ x in m..θ - φ, w x) =
        (-cos ((θ - φ) + φ) - cos (θ - φ - (θ - φ))) - (-cos (m + φ) - cos (θ - φ - m)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -cos (x + φ) - cos (θ - φ - x)) (fun x _ => ?_)
        (hwc.intervalIntegrable _ _)
      have a := ((hasDerivAt_id x).add_const φ).cos
      have b := ((hasDerivAt_id x).const_sub (θ - φ)).cos
      refine (a.neg.sub b).congr_deriv ?_
      simp only [hw, id]; ring
    have h4 : (∫ x in m..θ - φ, w x) ≤ 1 / 2 := by
      rw [h3, show θ - φ + φ = θ by ring, sub_self, cos_zero]
      have e1 : cos (m + φ) = cos (θ / 2) * cos (m + φ - θ / 2) - sin (θ / 2) * sin (m + φ - θ / 2) := by
        rw [← cos_add]; congr 1; ring
      have e2 : cos (θ - φ - m) = cos (θ / 2) * cos (m + φ - θ / 2) + sin (θ / 2) * sin (m + φ - θ / 2) := by
        rw [← cos_sub]; congr 1; ring
      have e : cos (m + φ) + cos (θ - φ - m) = 2 * cos (θ / 2) * cos (m + φ - θ / 2) := by
        rw [e1, e2]; ring
      have hcl := cos_le_one (m + φ - θ / 2)
      have h2c : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
        have := cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        exact this
      nlinarith [sq_nonneg (cos (θ / 2) - 1 / 2)]
    have hP0 : 0 ≤ P / sin θ := div_nonneg (by positivity) hs.le
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h4 hP0
    linarith
  have hP2 : P / sin θ * (1 / 2) < sin θ := by
    have hl : (ψ - φ) / (2 * sin θ) < 0.57 := by
      rw [div_lt_iff₀ (by positivity)]
      have := pi_lt_d2
      linarith
    have hss : 0.87 < sin θ * sin θ := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, hP]
    linarith
  have hTV : TdOf θ φ ψ + (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) < 0 := by
    rw [hsum, hsplit]; linarith
  -- `0 < u/v < 1`
  have hdb : dOf θ φ ψ / bOf θ φ ψ < 1 := by rw [div_lt_one hb0]; linarith
  have hdb0 : 0 < dOf θ φ ψ / bOf θ φ ψ := div_pos hd0 hb0
  rw [hVD]
  rw [hVD] at hTV
  rcases le_total (TdOf θ φ ψ) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos hdb0.le h
    linarith
  · have := mul_le_mul_of_nonneg_right hdb.le h
    linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleFinal.lean (AngledSofa.ObtuseFive.gerverCrossingTest')
namespace AngledSofa.ObtuseFive
section
open Real Set



/-- **The test inequalities of Lemma A.2.1 at the Gerver roots** (proof of Lemma 16.4.2). -/
theorem gerverCrossingTest'_icc : GerverCrossingTest'_icc := fun _ hθ _ _ _ hroot =>
  ⟨gerver_projection_icc hθ hroot, gerver_testA_icc hθ hroot, gerver_testV_icc hθ hroot⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/GSimpleFinal.lean (AngledSofa.ObtuseFive.gerverSimple)
namespace AngledSofa.ObtuseFive
section
open Real Set



/-- **Lemma 16.4.2, first statement**: the Jacobian of the Gerver-type system is nonsingular at
every root over `[π/2, θ₂)`. -/
theorem gerverSimple_icc : GerverSimple_icc := gerverSimple_of_test'_icc gerverCrossingTest'_icc

end
end AngledSofa.ObtuseFive
