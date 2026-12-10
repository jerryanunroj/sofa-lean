import SofaProof.Acute.Triples
import SofaProof.Acute.Lem952
import SofaProof.Acute.SupportArea

/-!
# Lemma 9.4.4 (Tail endpoints on the bottom edge)

**Lemma 9.4.4.** If `K` satisfies (W), then `W^R_K` and `Z^L_K` lie in the bottom edge
`[V_L, V_R]`, and neither is an endpoint. More precisely
`(V_L)₁ < (Z^L_K)₁ < (W^R_K)₁ < (V_R)₁`.

Conventions of Section 9.4: `K` is a θ-cap (`IsCapθ θ θ K`, Definition 5.3.1) with
`0 < θ ≤ π/2`, `χ = θ − φ`, `V_L = cornerL θ θ K`, `V_R = cornerR θ K` (Lemma 5.3.2(d)),
`W^R_K = WR θ φ K` and `Z^L_K = ZL θ φ K` (the floor points of the cut lines, with abscissae
`(a(φ) − 1)/sin χ` and `−(b(χ) − 1)/sin χ`), and (W) is `WidthCond θ φ K`. The chapter takes
`0 < φ < θ/2`; we prove the lemma under the weaker hypothesis `0 ≤ φ < θ`. No injectivity
condition and no niche hypothesis are needed (unlike the inlined uses in
`Acute.exists_cut_contact_B`, `Acute.WR_mem`, which assume `K ∈ K^i_θ`).

The bottom edge of `K` is `K ∩ {y = 0} = [V_L, V_R]` (`lemma944_bottomEdge`, from
Lemma 5.3.2(d): `V_L, V_R ∈ K`, and every point of `K` lies between their abscissae).

## Proof (as printed)

By Lemma 5.5.1 the right cut meets the floor at least `tan(χ/2)` to the left of `V_R`
(`a(φ) ≤ (V_R)₁ sin χ + cos χ`, `IsCapθ.supportFn_al_le`); reflection gives the same margin at
the left end (`IsCapθ.supportFn_be_le'`). The two cuts occur in the correct order by Lemma 9.4.3.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

/-- The bottom edge of a θ-cap, `0 < θ ≤ π/2`: `K ∩ {y = 0} = [V_L, V_R]`. -/
theorem lemma944_bottomEdge (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) :
    K ∩ {p : ℝ² | p 1 = 0} = segment ℝ (cornerL θ θ K) (cornerR θ K) := by
  have hS := Setup.self hθ0 hθ1
  ext p
  constructor
  · rintro ⟨hp, hp1⟩
    exact mem_segment_of_floor (cornerL_one_self θ K) (cornerR_one θ K) hp1
      (hK.cornerL_le_coord hS hp) (hK.coord_le_cornerR hS hp)
  · intro hp
    refine ⟨hK.convex.segment_subset (hK.cornerL_mem hS) (hK.cornerR_mem hS) hp, ?_⟩
    obtain ⟨r, s, -, -, -, rfl⟩ := hp
    show (r • cornerL θ θ K + s • cornerR θ K) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cornerL_one_self, cornerR_one,
      mul_zero, add_zero]

/-- **Lemma 9.4.4**, the abscissae: `(V_L)₁ < (Z^L_K)₁ < (W^R_K)₁ < (V_R)₁` under (W). -/
theorem lemma944_lt (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 ≤ φ) (hφθ : φ < θ)
    (hK : IsCapθ θ θ K) (hW : WidthCond θ φ K) :
    cornerL θ θ K 0 < ZL θ φ K 0 ∧ ZL θ φ K 0 < WR θ φ K 0 ∧ WR θ φ K 0 < cornerR θ K 0 := by
  have hS := Setup.self hθ0 hθ1
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcχ : 0 ≤ cos (θ - φ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hc1 : cos (θ - φ) < 1 := by
    nlinarith [sin_sq_add_cos_sq (θ - φ), cos_le_one (θ - φ)]
  unfold WidthCond at hW
  have hb := hK.supportFn_be_le' hS (t := θ - φ) ⟨by linarith, by linarith⟩
  have ha := hK.supportFn_al_le hS (t := φ) ⟨hφ0, hφθ.le⟩
  have hZ : ZL θ φ K 0 = -(supportFn K (be (θ - φ)) - 1) / sin (θ - φ) := by simp [ZL]
  have hR : WR θ φ K 0 = (supportFn K (al θ φ) - 1) / sin (θ - φ) := by simp [WR]
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ, lt_div_iff₀ hsχ]; nlinarith
  · rw [hZ, hR, div_lt_div_iff_of_pos_right hsχ]; linarith
  · rw [hR, div_lt_iff₀ hsχ]; nlinarith

/-- **Lemma 9.4.4 (Tail endpoints on the bottom edge).** Let `K` be a θ-cap, `0 < θ ≤ π/2`,
`0 ≤ φ < θ`, satisfying (W). Then `W^R_K` and `Z^L_K` lie in the bottom edge
`[V_L, V_R] = K ∩ {y = 0}`, neither is an endpoint, and
`(V_L)₁ < (Z^L_K)₁ < (W^R_K)₁ < (V_R)₁`. -/
theorem lemma944 (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 ≤ φ) (hφθ : φ < θ)
    (hK : IsCapθ θ θ K) (hW : WidthCond θ φ K) :
    (WR θ φ K ∈ segment ℝ (cornerL θ θ K) (cornerR θ K) ∧ WR θ φ K ≠ cornerL θ θ K ∧
      WR θ φ K ≠ cornerR θ K) ∧
    (ZL θ φ K ∈ segment ℝ (cornerL θ θ K) (cornerR θ K) ∧ ZL θ φ K ≠ cornerL θ θ K ∧
      ZL θ φ K ≠ cornerR θ K) ∧
    (cornerL θ θ K 0 < ZL θ φ K 0 ∧ ZL θ φ K 0 < WR θ φ K 0 ∧ WR θ φ K 0 < cornerR θ K 0) := by
  obtain ⟨h1, h2, h3⟩ := lemma944_lt hθ0 hθ1 hφ0 hφθ hK hW
  have hseg : ∀ p : ℝ², p 1 = 0 → cornerL θ θ K 0 ≤ p 0 → p 0 ≤ cornerR θ K 0 →
      p ∈ segment ℝ (cornerL θ θ K) (cornerR θ K) := fun p hp1 hl hr =>
    mem_segment_of_floor (cornerL_one_self θ K) (cornerR_one θ K) hp1 hl hr
  refine ⟨⟨hseg _ (Tails.WR_one θ φ K) (by linarith) h3.le, fun h => ?_, fun h => ?_⟩,
    ⟨hseg _ (Tails.ZL_one θ φ K) h1.le (by linarith), fun h => ?_, fun h => ?_⟩, h1, h2, h3⟩
  · rw [h] at h2; linarith
  · rw [h] at h3; exact lt_irrefl _ h3
  · rw [h] at h1; exact lt_irrefl _ h1
  · rw [h] at h2; linarith

/-- **Lemma 9.4.4**, membership form: `W^R_K` and `Z^L_K` are points of the bottom edge
`K ∩ {y = 0}` of `K`. -/
theorem lemma944_mem (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 ≤ φ) (hφθ : φ < θ)
    (hK : IsCapθ θ θ K) (hW : WidthCond θ φ K) :
    WR θ φ K ∈ K ∩ {p : ℝ² | p 1 = 0} ∧ ZL θ φ K ∈ K ∩ {p : ℝ² | p 1 = 0} := by
  obtain ⟨⟨hR, -, -⟩, ⟨hZ, -, -⟩, -⟩ := lemma944 hθ0 hθ1 hφ0 hφθ hK hW
  rw [lemma944_bottomEdge hθ0 hθ1 hK]
  exact ⟨hR, hZ⟩

end AngledSofa.Paper
