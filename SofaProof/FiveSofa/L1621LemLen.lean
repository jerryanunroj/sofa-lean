import SofaProof.FiveSofa.L1621LemSetup
import SofaProof.Obtuse.PatternI.S1955Main
import SofaProof.ObtuseFive.PivotPhase

/-!
# The interface length exceeds `2/3`

At an interface root (`d = L`, `L + Φ = H∗`) the length satisfies `L > 2/3`. This is the bound
`M ≥ π/4 − (k − η + p)/2 > 2/3` of Section 16.3.2, used in the proof of Lemma 16.3.1
("mass `L − m_L > 1/3` since `L ≥ M > 2/3`").

The proof follows Section 16.1.3, "Recovery of the angle". `B ≥ 2s` (from `p ≤ (v − 1) sin L`)
and `sλ ≥ 2s` (Lemma 16.1.2) give `tan(Φ/2) = (a + sp)/(B + sλ) ≤ (a + sp)/(4s)`. Hence
`Φ ≤ (a + sp)/(2s)` and `L = θ/2 − Φ ≥ π/4 + a/2 − (a + sp)/(2s)`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments AngledSofa.ObtuseFive
  AngledSofa.Obtuse.PatternI

/-- The half-angle step: `B ≥ 2s`, `λ ≥ 2` give `4 s sin(Φ/2) ≤ (a + s p) cos(Φ/2)`. -/
theorem half_bound_alg {s a u v lam sn c : ℝ} (hs : 0 < s) (hsn : 0 < sn) (hlam : 2 ≤ lam)
    (hB : 2 * s ≤ s * (1 + v) - a * (s * u))
    (key : (a + s * (s * u)) * c = (s * (1 + v) - a * (s * u) + s * lam) * sn) :
    4 * s * sn ≤ (a + s * (s * u)) * c := by
  rw [key]
  have h1 : 2 * s ≤ s * lam := by
    have := mul_le_mul_of_nonneg_left hlam hs.le; linarith
  exact mul_le_mul_of_nonneg_right (by linarith) hsn.le

/-- The final numerical step of `two_thirds_lt_L`. -/
theorem len_final_alg {s a u θ φ : ℝ} (hs : 0.93 ≤ s) (hs1 : s ≤ 1)
    (ha1 : a < 7 / 20) (hu0 : 0 < u) (hu6 : u < 1 / 6) (hδa : a ≤ θ - π / 2)
    (hφ : 2 * s * φ ≤ a + s * (s * u)) : 2 / 3 < θ - θ / 2 - φ := by
  have hpi := pi_gt_d4
  have hs0 : 0 < s := by linarith
  have k1 : s * (s * u) ≤ 1 * (1 * u) :=
    mul_le_mul hs1 (mul_le_mul_of_nonneg_right hs1 hu0.le) (by positivity) zero_le_one
  have k2 : a * (1 - s) ≤ 7 / 20 * 0.07 :=
    mul_le_mul ha1.le (by linarith) (by linarith) (by norm_num)
  have k3 : s * (π / 2 + a) ≤ s * θ := mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have k4 : s * (3.1415 / 2 - 4 / 3) ≤ s * (π / 2 - 4 / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have k5 : 0.93 * (3.1415 / 2 - 4 / 3) ≤ s * (3.1415 / 2 - 4 / 3) :=
    mul_le_mul_of_nonneg_right hs (by norm_num)
  -- `2 s (θ/2 - φ) > 4 s/3`
  have key : 4 * s / 3 < 2 * s * (θ - θ / 2 - φ) := by
    have e1 : 2 * s * (θ - θ / 2 - φ) = s * θ - 2 * s * φ := by ring
    have e2 : s * (π / 2 + a) = s * (π / 2 - 4 / 3) + 4 * s / 3 + a - a * (1 - s) := by ring
    rw [e1]
    norm_num at k2 k4 k5 ⊢
    linarith
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 2 * s)
  linarith

/-- **`L > 2/3` at an interface root** (Section 16.3.2, `M > 2/3`). -/
theorem two_thirds_lt_L {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hr : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) : 2 / 3 < θ - ψ - φ := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts hθ
  have hpi := pi_gt_d4
  have hM := (momentSetup_obtuse hθ hr).1
  have hlam := (lamBounds_obtuse hθ hr).1
  have hφ0 : 0 < φ := hr.1
  have hL0 := hM.L_pos
  set L := θ - ψ - φ with hL
  set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hu
  set v := Y₁a θ φ lam 0 with hv
  have hv' : v = (gI θ lam φ - tan (θ / 2)) / sin θ := Y₁a_zero
  have hθ0 : 0 < θ := by linarith
  have hτ := tan_half_mul_sin_eq hθ0 hπ
  have E1 := phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
  have E2 := phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
  rw [← hu] at E1 E2
  rw [← hv'] at E2
  have hp := SetupO.p_le_sin hM
  rw [← hv] at hp
  have hu0 : 0 < u := hM.u_pos
  have hu6 : u < 1 / 6 := hM.u_lt
  have hsg : 0.93 ≤ sin θ := hM.s_ge
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  set s := sin θ with hsdef
  set a := -cos θ with hadef
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL0 (by linarith [hM.L_lt])
  have hsL1 : sin L ≤ 1 := sin_le_one L
  -- `v > 1` and `B ≥ 2s`
  have hsu : 0 < s * u := mul_pos hs hu0
  have hv1 : 0 < v - 1 := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hsL.le
    linarith
  have hB : 2 * s ≤ s * (1 + v) - a * (s * u) := by
    have k1 : a * (s * u) ≤ a * ((v - 1) * sin L) := mul_le_mul_of_nonneg_left hp ha0
    have k2 : a * sin L ≤ s := by nlinarith
    have k3 : a * ((v - 1) * sin L) ≤ s * (v - 1) := by nlinarith
    nlinarith
  -- the half-angle relation `(a + s p) cos(Φ/2) = (B + sλ) sin(Φ/2)`
  have hφ2 : φ < θ / 2 := by rw [hL, he] at hL0; linarith
  set h := φ / 2 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hh1 : h < π / 4 := by rw [hh]; linarith
  have hsφ : sin φ = 2 * sin h * cos h := by rw [← sin_two_mul, hh]; ring_nf
  have hcφ : cos φ = 2 * cos h ^ 2 - 1 := by rw [← cos_two_mul, hh]; ring_nf
  have pyth := sin_sq_add_cos_sq h
  have hc0 : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsn0 : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 (by linarith)
  rw [hsφ, hcφ] at E1 E2
  have key : (a + s * (s * u)) * cos h = (s * (1 + v) - a * (s * u) + s * lam) * sin h := by
    linear_combination cos h * E1 - sin h * E2 + cos h * pyth
  -- `4 s Φ/2 ≤ a + s p`
  have k1 := half_bound_alg hs hsn0 hlam hB key
  have htan : h ≤ sin h / cos h := by rw [← tan_eq_sin_div_cos]; exact le_tan hh0.le (by linarith)
  have k2 : h * cos h ≤ sin h := by rwa [le_div_iff₀ hc0] at htan
  have k3 : 4 * s * h ≤ a + s * (s * u) := by
    have k4 : 4 * s * (h * cos h) ≤ 4 * s * sin h := mul_le_mul_of_nonneg_left k2 (by linarith)
    have : (4 * s * h) * cos h ≤ (a + s * (s * u)) * cos h := by linarith
    exact le_of_mul_le_mul_right this hc0
  -- `a ≤ θ - π/2`
  have hδa : a ≤ θ - π / 2 := by
    rw [hadef, ← sin_sub_pi_div_two]; exact sin_le (by linarith [hθ.1])
  have hφ : 2 * s * φ ≤ a + s * (s * u) := by
    have : φ = 2 * h := by rw [hh]; ring
    rw [this]; linarith
  rw [hL, he]
  exact len_final_alg hsg hs1 ha1 hu0 hu6 hδa hφ

end AngledSofa.FiveSofa.L1621
