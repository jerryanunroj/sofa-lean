import SofaProof.Paper.Ch08_T813
import SofaProof.Paper.Ch08_P841Cap
import SofaProof.Acute.Uniq2Rigid

/-!
# Theorem 8.1.3 for the cap `K_θ` of Proposition 8.4.1

Theorem 8.1.3 is stated in `Ch08_T813.lean` for the explicit set `OnePhase.cap θ`. The paper's
`K_θ` is the cap of Proposition 8.4.1 at `ω = θ`, `cap841K θ θ` (`Ch08_P841Cap.lean`). The two
sets are defined from the same data:
* the one-phase arm is the stationary arm, `onePhaseArm θ = f_θ` (`t813cap_arm`), and
  `OnePhase.F = f_θ − τ`, `OnePhase.G = g − τ` with `g(t) = f_θ(θ − t)` (`t813cap_F`, `t813cap_G`);
* the one-phase outer corner `(Y₁, Y₂)` is the corner `y` of (8.10) translated by `(τ, 0)`,
  `τ = tan(θ/2)` (`t813cap_Y`). The one-phase files use the frame of the acute hallway, where
  `y(0) = (τ, 1)`; Proposition 8.4.1 uses `y(0) = (0, 1)`.

Hence `OnePhase.cap θ = K_θ + (τ, 0)` for every `0 < θ < π/2` (`t813cap_eq`). The two sets are
therefore not equal, but they differ by this horizontal translation. The niche, the area
functional and (WI) are invariant under it, so Theorem 8.1.3 holds for `K_θ` itself:
* `t813cap_first`: for `0 < θ ≤ φ*`, `K_θ` is a θ-cap with `N(K_θ) ⊆ K_θ` and (WI), and
  `K_θ ∖ N(K_θ)` is the translate of the moving sofa `S_θ` by `−(τ, 0)`, of area `A₁(θ)`;
* `t813cap_second`: for `φ* < θ < π/2`, `K_θ` is a θ-cap with `N(K_θ) ⊆ K_θ` and (WI), and
  `A(K_θ) < A₁(θ)` (`thm813_second` for `K_θ`);
* `t813cap_WI`, `t813cap_niche_subset`, `t813cap_onePhaseSofa_eq`: the same for every
  `0 < θ < π/2`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory
open AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- The one-phase arm is the stationary arm `f_θ` of Proposition 8.4.1. -/
theorem t813cap_arm : onePhaseArm θ = prop841f θ := rfl

/-- `OnePhase.F = f_θ − τ`. -/
theorem t813cap_F (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    OnePhase.F θ t = prop841f θ t - tan (θ / 2) := by
  rw [← t813cap_arm, OnePhase.onePhaseArm_eq hs hc]; ring

/-- `OnePhase.G = g − τ` with `g(t) = f_θ(θ − t)`. -/
theorem t813cap_G (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    OnePhase.G θ t = prop841f θ (θ - t) - tan (θ / 2) := t813cap_F hs hc (θ - t)

/-- The one-phase outer corner is the corner `y` of (8.10), translated by `(τ, 0)`. -/
theorem t813cap_Y (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    prop841y θ θ (prop841Z θ θ) t 0 = OnePhase.Y1 θ t - tan (θ / 2) ∧
      prop841y θ θ (prop841Z θ θ) t 1 = OnePhase.Y2 θ t := by
  have hZ : prop841Z θ θ = !₂[1 / sin θ - prop841f θ θ, 1] := by simp [prop841Z]
  have hF := t813cap_F hs hc
  have hG := t813cap_G hs hc t
  have hτ : tan (θ / 2) = (1 - cos θ) / sin θ := tan_half_eq hs
  constructor
  · simp only [prop841y, hZ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      v_al, v_be, OnePhase.Y1, OnePhase.m, hF, hG]
    simp
    rw [hτ]
    field_simp
    ring
  · simp only [prop841y, hZ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      v_al, v_be, OnePhase.Y2, hF, hG]
    simp
    rw [hτ]
    field_simp
    ring

/-- **`OnePhase.cap θ = K_θ + (τ, 0)`.** -/
theorem t813cap_eq (h0 : 0 < θ) (h1 : θ < π / 2) :
    OnePhase.cap θ = (· + !₂[tan (θ / 2), 0]) '' cap841K θ θ := by
  have hs := (cap841_sin_pos h1 h0 le_rfl).ne'
  have hc := (cap841_cos_pos h1 h0 le_rfl).ne'
  ext p
  rw [image_add_right, mem_preimage, cap841_mem_iff, mem_Pθ_iff, al_self, inner_u_pi_div_two]
  have e0 : (p + -!₂[tan (θ / 2), 0]) 0 = p 0 - tan (θ / 2) := by simp; ring
  have e1 : (p + -!₂[tan (θ / 2), 0]) 1 = p 1 := by simp
  show OnePhase.InCap θ (p 0) (p 1) ↔ _
  simp only [OnePhase.InCap, OnePhase.aval, OnePhase.bval, inner_u_al, inner_u_be, e0, e1]
  have hY : ∀ t, prop841y θ θ (prop841Z θ θ) t 0 = OnePhase.Y1 θ t - tan (θ / 2) ∧
      prop841y θ θ (prop841Z θ θ) t 1 = OnePhase.Y2 θ t := t813cap_Y hs hc
  constructor
  · rintro ⟨hy0, hy1, hw⟩
    refine ⟨⟨⟨hy0, hy1⟩, hy0, hy1⟩, fun t ht => ?_⟩
    obtain ⟨ha, hb⟩ := hw t ht
    rw [(hY t).1, (hY t).2]
    constructor <;> linarith
  · rintro ⟨⟨⟨hy0, hy1⟩, -, -⟩, hw⟩
    refine ⟨hy0, hy1, fun t ht => ?_⟩
    obtain ⟨ha, hb⟩ := hw t ht
    rw [(hY t).1, (hY t).2] at ha hb
    constructor <;> linarith

/-! ## Invariance under the horizontal translation -/

theorem t813cap_outerC_translate {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty)
    (hs : sin θ ≠ 0) (q : ℝ²) (t : ℝ) :
    outerC θ ((· + q) '' K) t = outerC θ K t + q := by
  refine eq_of_inner_u_al_u_be (t := t) hs ?_ ?_
  · rw [outerC_eq_cornerAt, inner_cornerAt_u_al hs, supportFn_translate hK hne, inner_add_left,
      outerC_eq_cornerAt, inner_cornerAt_u_al hs]
  · rw [outerC_eq_cornerAt, inner_cornerAt_u_be hs, supportFn_translate hK hne, inner_add_left,
      outerC_eq_cornerAt, inner_cornerAt_u_be hs]

theorem t813cap_volume_translate (A : Set ℝ²) (q : ℝ²) :
    volume ((· + q) '' A) = volume A := by
  rw [image_add_right]; exact measure_preimage_add_right volume (-q) A

section

variable (h0 : 0 < θ) (h1 : θ < π / 2)
include h0 h1

theorem t813cap_niche (q : ℝ) :
    nicheθ θ θ ((· + !₂[q, 0]) '' cap841K θ θ) = (· + !₂[q, 0]) '' nicheθ θ θ (cap841K θ θ) :=
  nicheθ_image_add_horiz (cap841_isCompact h1 h0 le_rfl) (cap841_nonempty h1 h0 le_rfl) q

/-- (WI) for `K_θ` (Theorem 8.1.3, first sentence), for every `0 < θ < π/2`. -/
theorem t813cap_WI : WIθ θ θ (cap841K θ θ) := by
  have hs := (cap841_sin_pos h1 h0 le_rfl).ne'
  intro a ha b hb hab
  have h := thm813_WI h0 h1 ha hb hab
  simp only [t813cap_eq h0 h1, innerC, t813cap_outerC_translate (cap841_isCompact h1 h0 le_rfl)
    (cap841_nonempty h1 h0 le_rfl) hs] at h
  simp only [innerC]
  simp only [PiLp.sub_apply] at h ⊢
  simp at h
  linarith

/-- `N(K_θ) ⊆ K_θ` for every `0 < θ < π/2`. -/
theorem t813cap_niche_subset : nicheθ θ θ (cap841K θ θ) ⊆ cap841K θ θ := by
  have h := thm813_niche_subset h0 h1
  rw [t813cap_eq h0 h1, t813cap_niche h0 h1] at h
  exact (image_subset_image_iff (add_left_injective _)).1 h

/-- `S_θ = (K_θ ∖ N(K_θ)) + (τ, 0)` for every `0 < θ < π/2`. -/
theorem t813cap_onePhaseSofa_eq :
    onePhaseSofa θ = (· + !₂[tan (θ / 2), 0]) '' (cap841K θ θ \ nicheθ θ θ (cap841K θ θ)) := by
  rw [thm813_onePhaseSofa_eq h0 h1, t813cap_eq h0 h1]
  exact sdiff_nicheθ_image_add_horiz (cap841_isCompact h1 h0 le_rfl)
    (cap841_nonempty h1 h0 le_rfl) _

theorem t813cap_areaθ :
    areaθ θ θ (OnePhase.cap θ) = areaθ θ θ (cap841K θ θ) := by
  rw [t813cap_eq h0 h1, areaθ, areaθ, t813cap_niche h0 h1, t813cap_volume_translate,
    t813cap_volume_translate]

end

/-- **Theorem 8.1.3, first sentence, for `K_θ`.** For `0 < θ ≤ φ*`, `K_θ` is a θ-cap with
`N(K_θ) ⊆ K_θ` satisfying (WI), and `K_θ ∖ N(K_θ)` is the moving sofa `S_θ` translated by
`−(τ, 0)`, of area `A₁(θ)`. -/
theorem t813cap_first (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    IsCapθ θ θ (cap841K θ θ) ∧ nicheθ θ θ (cap841K θ θ) ⊆ cap841K θ θ ∧
      WIθ θ θ (cap841K θ θ) ∧
      onePhaseSofa θ = (· + !₂[tan (θ / 2), 0]) '' (cap841K θ θ \ nicheθ θ θ (cap841K θ θ)) ∧
      (∃ m, IsMovingSofa θ (onePhaseSofa θ) m) ∧
      volume (cap841K θ θ \ nicheθ θ θ (cap841K θ θ)) = ENNReal.ofReal (A₁ θ) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hspec := OnePhase.onePhaseSofa_spec θ h0 hφ
  have heq := t813cap_onePhaseSofa_eq h0 h1
  refine ⟨cap841_isCapθ h1 h0 le_rfl, t813cap_niche_subset h0 h1, t813cap_WI h0 h1, heq,
    hspec.1, ?_⟩
  rw [← hspec.2, heq, t813cap_volume_translate]

/-- **Theorem 8.1.3, second sentence, for `K_θ`.** For `φ* < θ < π/2`, `K_θ` is a θ-cap with
`N(K_θ) ⊆ K_θ` satisfying (WI), and `A(K_θ) = |K_θ| − |N(K_θ)| < A₁(θ)`. -/
theorem t813cap_second (hφ : φStar < θ) (h1 : θ < π / 2) :
    IsCapθ θ θ (cap841K θ θ) ∧ nicheθ θ θ (cap841K θ θ) ⊆ cap841K θ θ ∧
      WIθ θ θ (cap841K θ θ) ∧ areaθ θ θ (cap841K θ θ) < A₁ θ := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  refine ⟨cap841_isCapθ h1 h0 le_rfl, t813cap_niche_subset h0 h1, t813cap_WI h0 h1, ?_⟩
  rw [← t813cap_areaθ h0 h1]
  exact (thm813_second hφ h1).2

end AngledSofa.Paper
