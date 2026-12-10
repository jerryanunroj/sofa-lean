import SofaProof.Obtuse.PatternI.S1948Wedge
import SofaProof.Obtuse.PatternI.S1948Point
import SofaProof.Obtuse.PatternI.S1911Lem1911

/-!
# Lemma 19.4.7 (wedges in the cap), as printed

"Let `K` be a tight regular cap and `0 < t < θ` with `0 < q₂(t) ≤ 1`, `A_{V_R}(t) ≥ 0` and
`B_{V_L}(t) ≥ 0`. Then the base `[X_β(t), X_α(t)]` lies in the floor edge `[V_L, V_R]`, and
`W(t) ∩ {p₂ > 0} ⊂ K`." The printed proof starts: "The floor formulas and `q₂(t) > 0` give
`V_{L,1} ≤ X_β(t)₁ < X_α(t)₁ ≤ V_{R,1}`."

The repository's `wedge_sub_cap` (`S1948Wedge.lean`) proves the containment of the wedge; the
inequalities on the feet are internal to its proof. Here `lem1947` states all of it, for
`π/2 < θ < π`, with Lemma 19.1.1 supplied by `lem1911_of_lt_pi`:

* the feet `X_α(t) = footAl θ K t`, `X_β(t) = footBe θ K t` lie on the floor `{p₂ = 0}`;
* `V_{L,1} ≤ X_β(t)₁ < X_α(t)₁ ≤ V_{R,1}`;
* every floor point between the feet lies in `K` (so the base lies in the floor edge
  `K ∩ {p₂ = 0} = [V_L, V_R]`);
* `W(t) ∩ {p₂ > 0} ⊆ K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- The floor formulas: `V_{L,1} ≤ X_β(t)₁ < X_α(t)₁ ≤ V_{R,1}` when `0 < t < θ < π`,
`q₂(t) > 0`, `A_{V_R}(t) ≥ 0` and `B_{V_L}(t) ≥ 0`. -/
theorem feet_order1947 (hθπ : θ < π) {t : ℝ} (ht0 : 0 < t) (htθ : t < θ)
    (hq0 : 0 < cornerH θ K t) (hVR : 0 ≤ wallAz θ K (vRI K) t)
    (hVL : 0 ≤ wallBz θ K (vLI K) t) :
    vLI K 0 ≤ footBe θ K t 0 ∧ footBe θ K t 0 < footAl θ K t 0 ∧ footAl θ K t 0 ≤ vRI K 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθπ
  have hs1 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hs2 : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin := sin_eq_add θ t
  have eA := wallAz_footAl θ K t
  have eB := wallBz_footBe θ K t
  rw [wallAz_coord, footAl_one hs2.ne'] at eA
  rw [wallBz_coord, footBe_one hs1.ne'] at eB
  rw [wallAz_coord, vRI_one] at hVR
  rw [wallBz_coord, vLI_one] at hVL
  set q0 := innerC θ K t 0
  set h := cornerH θ K t
  set a := footAl θ K t 0
  set b := footBe θ K t 0
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (b - vLI K 0) * sin t := by nlinarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this hs1)
  · have e : (a - b) * (sin t * sin (θ - t)) = h * sin θ := by
      rw [hsin]; linear_combination sin t * eA + sin (θ - t) * eB
    have : 0 < (a - b) * (sin t * sin (θ - t)) := by rw [e]; exact mul_pos hq0 hs
    linarith [pos_of_mul_pos_left this (mul_pos hs1 hs2).le]
  · have : 0 ≤ (vRI K 0 - a) * sin (θ - t) := by nlinarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this hs2)

/-- **Lemma 19.4.7** (wedges in the cap), for `π/2 < θ < π`. Let `K` be a tight regular cap
and `0 < t < θ` with `0 < q₂(t) ≤ 1`, `A_{V_R}(t) ≥ 0` and `B_{V_L}(t) ≥ 0`. Then the feet
`X_β(t)`, `X_α(t)` lie on the floor with `V_{L,1} ≤ X_β(t)₁ < X_α(t)₁ ≤ V_{R,1}`, the base
`[X_β(t), X_α(t)]` lies in the floor edge of `K`, and `W(t) ∩ {p₂ > 0} ⊆ K`. -/
theorem lem1947 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hT : IsTight θ K) (hK : IsRegularCapI θ K)
    {t : ℝ} (ht0 : 0 < t) (htθ : t < θ) (hq0 : 0 < cornerH θ K t) (hq1 : cornerH θ K t ≤ 1)
    (hVR : 0 ≤ wallAz θ K (vRI K) t) (hVL : 0 ≤ wallBz θ K (vLI K) t) :
    footBe θ K t 1 = 0 ∧ footAl θ K t 1 = 0 ∧
      (vLI K 0 ≤ footBe θ K t 0 ∧ footBe θ K t 0 < footAl θ K t 0 ∧ footAl θ K t 0 ≤ vRI K 0) ∧
      (∀ x : ℝ, footBe θ K t 0 ≤ x → x ≤ footAl θ K t 0 → (!₂[x, 0] : ℝ²) ∈ K) ∧
      ∀ z ∈ wedgeS θ K t, 0 < z 1 → z ∈ K := by
  have hs1 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hs2 : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hord := feet_order1947 hθπ ht0 htθ hq0 hVR hVL
  have hC := hK.isCap
  refine ⟨footBe_one hs1.ne', footAl_one hs2.ne', hord, fun x h1 h2 => ?_, fun z hz hz1 =>
    wedge_sub_cap hθ1 hθπ (lem1911_of_lt_pi hθ1 hθπ) hT hK ht0 htθ hq0 hq1 hVR hVL hz hz1⟩
  exact floor_mem_of_between hC.isCompact hC.convex hK.grounded (by simp)
    (by rw [vec_coord_zero]; linarith [hord.1]) (by rw [vec_coord_zero]; linarith [hord.2.2])

end AngledSofa.Obtuse.PatternI
