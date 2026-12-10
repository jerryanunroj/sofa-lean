import SofaProof.Obtuse.PatternI.Ch20Ext
import Sofa.Mirror
import Sofa.Hausdorff

/-!
# The witness step of the proof of Theorem 20.9.4

`extLimit2094_of`: the limit statement `ExtLimit2094` from Lemma 20.9.2 (`Lem2092`) and the
strict reverse inequality for `G_θ` stated in the same lemma (`GReverse2092`). We follow the
second paragraph of the proof of Theorem 20.9.4. By Lemma 20.9.2 each member `S` has a witness
`(u, ν)` with `u ∈ [0, θ]`, `ν ∈ [0, π] ⊆ J` and `h_S(ν) < q_S(u) · u_ν` (20.18). A separation
of the reflection gives one in the original frame (`witness_of_separation_reflectX`). The
function `(u, ν) ↦ h(ν) − q(u) · u_ν` depends continuously, and uniformly in `(u, ν)`, on the
support function (`qdot_sub_le`). For a translate of `G_θ` it is bounded below by some `δ > 0`
on the compact set `[0, θ] × [0, π]`. So it is positive for every set close to `G_θ`, which
excludes the witnesses.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace

/-- The strict reverse inequality for `G_θ` (**Lemma 20.9.2**, last sentence): for all
`u ∈ [0, θ]` and `ν ∈ J = [π/2 − θ, π/2 + θ]`, `q_G(u) · u_ν < h_G(ν)`. In the paper: every
corner `q_G(u)` lies in the interior of `K*` or in the relative interior of its floor, whose
normal is outside `J`. -/
def GReverse2092 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ w ∈ Icc 0 θ, ∀ ν ∈ Jθ θ,
    ⟪innerC θ (Gobtuse θ) w, u ν⟫ < supportFn (Gobtuse θ) ν

theorem inner_v_u_sin (x y : ℝ) : ⟪v x, u y⟫ = sin (y - x) := by
  rw [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, sin_sub]; ring

theorem inner_u_u_cos (x y : ℝ) : ⟪u x, u y⟫ = cos (y - x) := by
  rw [inner_eq, u_coord_zero, u_coord_one, u_coord_zero, u_coord_one, cos_sub]; ring

/-- `sin(β − α) (z · u_ν) = sin(β − ν) (z · u_α) + sin(ν − α) (z · u_β)`. -/
theorem sin_mul_inner_u' (z : ℝ²) (α β ν : ℝ) :
    sin (β - α) * ⟪z, u ν⟫ = sin (β - ν) * ⟪z, u α⟫ + sin (ν - α) * ⟪z, u β⟫ := by
  simp only [inner_eq, u_coord_zero, u_coord_one, sin_sub]
  ring

/-- `q(u) · u_ν` in terms of the support function `h`. -/
def qdot (θ : ℝ) (h : ℝ → ℝ) (w ν : ℝ) : ℝ :=
  (sin θ)⁻¹ * (h (be w) * sin (ν - al θ w) - h (al θ w) * sin (ν - be w)) -
    (1 + cos θ)⁻¹ * (cos (ν - al θ w) + cos (ν - be w))

theorem inner_innerC_u (θ : ℝ) (S : Set ℝ²) (w ν : ℝ) :
    ⟪innerC θ S w, u ν⟫ = qdot θ (supportFn S) w ν := by
  simp only [innerC, outerC, wθ, qdot, inner_sub_left, real_inner_smul_left, inner_add_left,
    inner_v_u_sin, inner_u_u_cos]

theorem continuous_qdot (θ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous fun p : ℝ × ℝ => qdot θ h p.1 p.2 := by
  unfold qdot al be
  fun_prop

/-- `q · u_ν` depends 2/s-Lipschitz on the support values. -/
theorem abs_qdot_sub_le {θ : ℝ} (hs : 0 < sin θ) {h₁ h₂ : ℝ → ℝ} {D : ℝ}
    (hD : ∀ φ, |h₁ φ - h₂ φ| ≤ D) (w ν : ℝ) :
    |qdot θ h₁ w ν - qdot θ h₂ w ν| ≤ 2 / sin θ * D := by
  have e : qdot θ h₁ w ν - qdot θ h₂ w ν = (sin θ)⁻¹ * ((h₁ (be w) - h₂ (be w)) *
      sin (ν - al θ w) - (h₁ (al θ w) - h₂ (al θ w)) * sin (ν - be w)) := by
    unfold qdot; ring
  rw [e, abs_mul, abs_inv, abs_of_pos hs]
  have a1 := hD (be w)
  have a2 := hD (al θ w)
  have b1 := abs_sin_le_one (ν - al θ w)
  have b2 := abs_sin_le_one (ν - be w)
  have : |(h₁ (be w) - h₂ (be w)) * sin (ν - al θ w) -
      (h₁ (al θ w) - h₂ (al θ w)) * sin (ν - be w)| ≤ 2 * D := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    nlinarith [abs_nonneg (h₁ (be w) - h₂ (be w)), abs_nonneg (h₁ (al θ w) - h₂ (al θ w)),
      abs_nonneg (sin (ν - al θ w)), abs_nonneg (sin (ν - be w))]
  calc (sin θ)⁻¹ * _ ≤ (sin θ)⁻¹ * (2 * D) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 / sin θ * D := by ring

/-- Adding a linear function `⟪v, u ·⟫` to `h` adds `⟪v, u ν⟫` to `q · u_ν`. -/
theorem qdot_add_linear {θ : ℝ} (hs : sin θ ≠ 0) (h : ℝ → ℝ) (x : ℝ²) (w ν : ℝ) :
    qdot θ (fun φ => h φ + ⟪x, u φ⟫) w ν = qdot θ h w ν + ⟪x, u ν⟫ := by
  have key := sin_mul_inner_u' x (al θ w) (be w) ν
  rw [show be w - al θ w = θ by unfold be al; ring] at key
  unfold qdot
  field_simp
  rw [show sin (ν - be w) = -sin (be w - ν) by rw [← sin_neg]; ring_nf]
  linear_combination (-1) * key

/-- Reflection in the vertical axis: `q_{rS}(u) · u_ν = q_S(θ − u) · u_{π − ν}`. -/
theorem qdot_reflect (θ : ℝ) (h : ℝ → ℝ) (w ν : ℝ) :
    qdot θ (fun φ => h (π - φ)) w ν = qdot θ h (θ - w) (π - ν) := by
  unfold qdot al be
  simp only
  have e1 : π - (w + π / 2) = θ - w + (π / 2 - θ) := by ring
  have e2 : π - (w + (π / 2 - θ)) = θ - w + π / 2 := by ring
  rw [e1, e2]
  have s1 : sin (ν - (w + (π / 2 - θ))) = -sin (π - ν - (θ - w + π / 2)) := by
    rw [← sin_neg]; congr 1; ring
  have s2 : sin (ν - (w + π / 2)) = -sin (π - ν - (θ - w + (π / 2 - θ))) := by
    rw [← sin_neg]; congr 1; ring
  have c1 : cos (ν - (w + (π / 2 - θ))) = cos (π - ν - (θ - w + π / 2)) := by
    rw [← cos_neg]; congr 1; ring
  have c2 : cos (ν - (w + π / 2)) = cos (π - ν - (θ - w + (π / 2 - θ))) := by
    rw [← cos_neg]; congr 1; ring
  rw [s1, s2, c1, c2]
  ring

theorem reflectX_eq_mirror (S : Set ℝ²) : reflectX S = mirror (π / 2) '' S := by
  unfold reflectX
  congr 1
  funext z
  ext i
  fin_cases i <;> simp [mirror, show π / 2 + π / 2 = π by ring, cos_pi, sin_pi]

theorem supportFn_reflectX (S : Set ℝ²) (φ : ℝ) :
    supportFn (reflectX S) φ = supportFn S (π - φ) := by
  rw [reflectX_eq_mirror, supportFn_mirror]
  congr 1; ring

/-- A witness to (20.18): `u ∈ [0, θ]`, `ν ∈ [0, π]` and `h_S(ν) < q_S(u) · u_ν`. -/
def Witness (θ : ℝ) (S : Set ℝ²) : Prop :=
  ∃ w ∈ Icc 0 θ, ∃ ν ∈ Icc 0 π, supportFn S ν < qdot θ (supportFn S) w ν

theorem witness_of_separation {θ : ℝ} {S : Set ℝ²} (h : Separation θ S) : Witness θ S := by
  obtain ⟨w, hw, ν, -, -, hν0, hν1, -, -, -, -, hlt⟩ := h
  refine ⟨w, hw, ν, ⟨hν0.le, by linarith [pi_pos]⟩, ?_⟩
  rwa [← inner_innerC_u]

theorem witness_of_separation_reflectX {θ : ℝ} {S : Set ℝ²} (h : Separation θ (reflectX S)) :
    Witness θ S := by
  obtain ⟨w, hw, ν, -, -, hν0, hν1, -, -, -, -, hlt⟩ := h
  refine ⟨θ - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, π - ν,
    ⟨by linarith [pi_pos], by linarith⟩, ?_⟩
  rw [inner_innerC_u, supportFn_reflectX] at hlt
  have e : supportFn (reflectX S) = fun φ => supportFn S (π - φ) :=
    funext (supportFn_reflectX S)
  rwa [e, qdot_reflect] at hlt

/-- **The witness step** of the proof of Theorem 20.9.4 (second paragraph): `ExtLimit2094`
from Lemma 20.9.2 and the strict reverse inequality for `G_θ`. -/
theorem extLimit2094_of (h2092 : Lem2092) (hR : GReverse2092) : ExtLimit2094 := by
  intro θ h0 hc Ss L hS hLc hLne hlim _ _ _ _ _ ⟨x, hLx⟩
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hG : IsCompact (Gobtuse θ) := (gobtuseMem θ h0 hc).1
  have hGne : (Gobtuse θ).Nonempty := by
    obtain ⟨p, hp⟩ := hLne
    rw [hLx] at hp
    obtain ⟨q, hq, -⟩ := hp
    exact ⟨q, hq⟩
  set xv : ℝ² := !₂[x, 0] with hxv
  have hLsupp : supportFn L = fun φ => supportFn (Gobtuse θ) φ + ⟪xv, u φ⟫ := by
    funext φ; rw [hLx]; exact supportFn_translate hG hGne xv φ
  -- the gap function of `L`
  set g : ℝ × ℝ → ℝ := fun p => supportFn L p.2 - qdot θ (supportFn L) p.1 p.2 with hg
  have gc : Continuous g := by
    have := continuous_supportFn hLc hLne
    exact (this.comp continuous_snd).sub (continuous_qdot θ this)
  set Kset : Set (ℝ × ℝ) := Icc 0 θ ×ˢ Icc 0 π with hK
  have hKc : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have gpos : ∀ p ∈ Kset, 0 < g p := by
    rintro ⟨w, ν⟩ ⟨hw, hν⟩
    have hνJ : ν ∈ Jθ θ := ⟨by linarith [hν.1], by linarith [hν.2]⟩
    have := hR θ h0 hc w hw ν hνJ
    rw [inner_innerC_u] at this
    simp only [hg, hLsupp, qdot_add_linear hs.ne']
    linarith
  obtain ⟨p0, hp0, hmin⟩ := hKc.exists_isMinOn ⟨(0, 0), ⟨le_rfl, by linarith⟩,
    ⟨le_rfl, pi_pos.le⟩⟩ gc.continuousOn
  set δ := g p0 with hδ
  have hδ0 : 0 < δ := gpos p0 hp0
  set C := 1 + 2 / sin θ with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 (δ / C) (div_pos hδ0 hC0)).exists
  obtain ⟨hSI, -, -, ⟨pt, hpt, -⟩, -, -⟩ := hS n
  have hSc : IsCompact (Ss n) := hSI.1
  have hSne : (Ss n).Nonempty := ⟨pt, hpt⟩
  set d := hausdorffDist (Ss n) L
  have hd : ∀ φ, |supportFn (Ss n) φ - supportFn L φ| ≤ d := fun φ =>
    abs_supportFn_sub_le_hausdorffDist hSc hLc hSne hLne φ
  obtain ⟨w, hw, ν, hν, hlt⟩ : Witness θ (Ss n) := by
    rcases h2092 θ h0 hc (Ss n) (hS n) with h | h
    · exact witness_of_separation h
    · exact witness_of_separation_reflectX h
  have h1 := abs_le.1 (hd ν)
  have h2 := abs_le.1 (abs_qdot_sub_le hs hd w ν)
  have hmw : δ ≤ g (w, ν) := hmin ⟨hw, hν⟩
  have hCd : C * d < δ := by
    rw [lt_div_iff₀ hC0] at hn; linarith
  simp only [hg] at hmw
  have : 2 / sin θ * d + d = C * d := by rw [hC]; ring
  linarith

end AngledSofa.Obtuse.PatternI
