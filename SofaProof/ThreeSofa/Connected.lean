import SofaProof.ThreeSofa.Slices

/-!
# Connectedness of the three-phase sofa (Proposition 13.3.5)

From the slice description `mem_iff_of_swept`, every point of `G_θ` left of the axis
`x = x₀` is joined to the top point `(x₀, 1)` inside `G_θ`: along its slice to the left wall
`(c_β₁(σ(y)), y)`, up the outer arc `c_β` to `c_β(0) = (c_β₁(0), 1)`, and along the top edge
to `(x₀, 1)`. The points right of the axis are handled by the reflection `x ↦ 2x₀ - x`,
which preserves `G_θ`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set

set_option linter.unusedSectionVars false

theorem eq_vec2 (p : EuclideanSpace ℝ (Fin 2)) : p = !₂[p 0, p 1] := by
  ext i; fin_cases i <;> simp

theorem continuous_vec2 {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t => (!₂[X t, Y t] : EuclideanSpace ℝ (Fin 2)) := by
  fun_prop

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
  (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) (hN : SweptNiche θ t₁)
include h1 h1' h2 hW hN

/-- `G_θ` is symmetric about the axis `x = x₀`. -/
theorem mem_reflect {x y : ℝ} (h : !₂[x, y] ∈ threePhaseSofa θ t₁) :
    !₂[2 * x0 θ t₁ - x, y] ∈ threePhaseSofa θ t₁ := by
  rw [H.mem_iff_of_swept h1 h1' h2 hN] at h ⊢
  obtain ⟨hy, ⟨ha, hb⟩, hn⟩ := h
  refine ⟨hy, ⟨by linarith, by linarith⟩, fun ⟨c1, c2, c3⟩ => hn ⟨c1, by linarith, by linarith⟩⟩

theorem Lc_cy {r : ℝ} (hr : r ∈ Icc 0 (θ - t₁)) : Lc θ t₁ (cy θ t₁ r) = cx θ t₁ r := by
  rw [Lc, (H.cy_strictAnti h1 h1' h2).injOn.leftInvOn_invFunOn hr]

/-- A point of `G_θ` left of the axis is joined to `(x₀, 1)` inside `G_θ`. -/
theorem exists_conn_left {x y : ℝ} (hm : !₂[x, y] ∈ threePhaseSofa θ t₁) (hx : x ≤ x0 θ t₁) :
    ∃ C ⊆ threePhaseSofa θ t₁, IsPreconnected C ∧ !₂[x, y] ∈ C ∧ !₂[x0 θ t₁, 1] ∈ C := by
  have hm' := (H.mem_iff_of_swept h1 h1' h2 hN x y).1 hm
  obtain ⟨hy, ⟨hLx, hxR⟩, hn⟩ := hm'
  obtain ⟨σ, hσ, hσy, hσL⟩ := H.Lc_spec h1 h1' h2 hy
  have hHn := H.Hn_le_one h1 h1' h2
  have hc0x := H.cx0_le_x0 h1 h1' h2 hW
  have hL1 : Lc θ t₁ 1 = cx θ t₁ 0 := by
    have := H.Lc_cy h1 h1' h2 hW hN ⟨le_rfl, H.psi_pos.le⟩
    rwa [H.cy_zero] at this
  set A := (fun s => (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) '' Icc (Lc θ t₁ y) x
  set B := (fun r => (!₂[cx θ t₁ r, cy θ t₁ r] : EuclideanSpace ℝ (Fin 2))) '' Icc 0 σ
  set D := (fun s => (!₂[s, 1] : EuclideanSpace ℝ (Fin 2))) '' Icc (cx θ t₁ 0) (x0 θ t₁)
  have hA : IsPreconnected A := isPreconnected_Icc.image _
    (continuous_vec2 continuous_id continuous_const).continuousOn
  have hB : IsPreconnected B := isPreconnected_Icc.image _
    (continuous_vec2 H.continuous_cx H.continuous_cy).continuousOn
  have hD : IsPreconnected D := isPreconnected_Icc.image _
    (continuous_vec2 continuous_id continuous_const).continuousOn
  have hAB : (!₂[Lc θ t₁ y, y] : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B :=
    ⟨⟨_, ⟨le_rfl, hLx⟩, rfl⟩, ⟨σ, ⟨hσ.1, le_rfl⟩, show !₂[cx θ t₁ σ, cy θ t₁ σ] = _ by rw [hσy, hσL]⟩⟩
  have hBD : (!₂[cx θ t₁ 0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ B ∩ D :=
    ⟨⟨0, ⟨le_rfl, hσ.1⟩, show !₂[cx θ t₁ 0, cy θ t₁ 0] = _ by rw [H.cy_zero]⟩, ⟨_, ⟨le_rfl, hc0x⟩, rfl⟩⟩
  refine ⟨A ∪ B ∪ D, ?_, (hA.union _ hAB.1 hAB.2 hB).union _ (Or.inr hBD.1) hBD.2 hD,
    Or.inl (Or.inl ⟨x, ⟨hLx, le_rfl⟩, rfl⟩), Or.inr ⟨x0 θ t₁, ⟨hc0x, le_rfl⟩, rfl⟩⟩
  rintro p ((⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩)
  · rw [H.mem_iff_of_swept h1 h1' h2 hN]
    refine ⟨hy, ⟨hs.1, by linarith [hs.2]⟩, fun ⟨c1, c2, c3⟩ => hn ⟨c1, by linarith [hs.2], ?_⟩⟩
    linarith [hs.2]
  · have hr' : r ∈ Icc 0 (θ - t₁) := ⟨hr.1, hr.2.trans hσ.2⟩
    have hcy : cy θ t₁ r ∈ Icc (0 : ℝ) 1 := by
      rw [← H.image_cy h1 h1' h2]; exact ⟨r, hr', rfl⟩
    have hcx := H.cx_le_cx0 h1 h1' h2 hW hr'.1 hr'.2
    rw [H.mem_iff_of_swept h1 h1' h2 hN, H.Lc_cy h1 h1' h2 hW hN hr']
    refine ⟨hcy, ⟨le_rfl, by linarith⟩, fun ⟨c1, c2, c3⟩ => ?_⟩
    have := H.cx0_le_Ln h1 h1' h2 hW ⟨hcy.1, c1.le⟩
    linarith
  · rw [H.mem_iff_of_swept h1 h1' h2 hN, hL1]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨hs.1, by linarith [hs.2]⟩, fun ⟨c1, _, _⟩ => by linarith⟩

/-- **`G_θ` is connected** (Proposition 13.3.5), given the swept niche. -/
theorem isPreconnected_sofa : IsPreconnected (threePhaseSofa θ t₁) := by
  refine isPreconnected_of_forall (!₂[x0 θ t₁, 1]) fun p hp => ?_
  rw [eq_vec2 p] at hp ⊢
  rcases le_or_gt (p 0) (x0 θ t₁) with hx | hx
  · obtain ⟨C, hC, hCc, hpC, h0C⟩ := H.exists_conn_left h1 h1' h2 hW hN hp hx
    exact ⟨C, hC, h0C, hpC, hCc⟩
  · have hp' := H.mem_reflect h1 h1' h2 hW hN hp
    obtain ⟨C, hC, hCc, hpC, h0C⟩ :=
      H.exists_conn_left h1 h1' h2 hW hN hp' (by linarith)
    set R := fun q : EuclideanSpace ℝ (Fin 2) => (!₂[2 * x0 θ t₁ - q 0, q 1] : EuclideanSpace ℝ (Fin 2))
    have hRc : Continuous R := by simp only [R]; fun_prop
    refine ⟨R '' C, ?_, ⟨_, h0C, ?_⟩, ⟨_, hpC, ?_⟩, hCc.image _ hRc.continuousOn⟩
    · rintro _ ⟨q, hq, rfl⟩
      have := H.mem_reflect h1 h1' h2 hW hN (eq_vec2 q ▸ hC hq)
      exact this
    · simp only [R]; congr 1; simp; ring
    · simp only [R]; congr 1; simp
end Hyp

end AngledSofa.ThreeSofa
