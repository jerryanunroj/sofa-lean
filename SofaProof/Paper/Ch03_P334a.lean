import SofaProof.Acute.RotationBounds
import SofaProof.Obtuse.Relaxed

/-!
# Proposition 3.3.4(a) (the strip bound), as printed

**Proposition 3.3.4(a)** (Strip.) If `S ∈ S(Θ)` and `t ∈ Θ` with `sin t ≠ 0 ≠ sin(θ − t)`, then
`|S| ≤ 1/|sin t| + 1/|sin(θ − t)|`; in particular `µ*_I ≤ 2/sin(θ/2)`.

`S(Θ)` is `Obtuse.relaxed θ Θ` and `µ*_I` is `Obtuse.muI θ` (Definition 3.1.2). Part (b) is
`Acute.prop334b` (`RotationBounds.lean`). The first statement holds for every real `θ`; the
bound on `µ*_I` is stated for `0 < θ < π`, the hallway angles of the paper.

## Proof (as printed)

Two unit strips with normals making an angle `γ` meet in a parallelogram of area `1/|sin γ|`.
Intersect `P = {0 ≤ y ≤ 1}` with the two strips containing the arms of `L_t(y)`, whose normals
`u_β(t)`, `u_α(t)` make the angles `t` and `θ − t` with the vertical, and add the areas. Each
horizontal slice of the strip normal to `u_φ` has length `1/|cos φ|`, and
`|cos β(t)| = |sin t|`, `|cos α(t)| = |sin(θ − t)|` (Cavalieri, `Acute.volume_le_of_slices`).
Taking `t = θ/2` gives the bound for `µ*_I`.

## Main statements

* `prop334a_strip_volume_le`: a compact part of `P` in a unit strip normal to `u_φ` has area at
  most `1/|cos φ|`.
* `prop334a`: Proposition 3.3.4(a).
* `prop334a_muI`: `µ*_I ≤ 2/sin(θ/2)`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- A compact subset of `P` that lies in a unit strip `{c − 1 ≤ p · u_φ ≤ c}` with
`cos φ ≠ 0` has area at most `1/|cos φ|`. -/
theorem prop334a_strip_volume_le {A : Set ℝ²} (hA : MeasurableSet A) (hP : A ⊆ Hstrip)
    {φ c : ℝ} (hφ : cos φ ≠ 0) (hstrip : ∀ p ∈ A, c - 1 ≤ ⟪p, u φ⟫ ∧ ⟪p, u φ⟫ ≤ c) :
    volume A ≤ ENNReal.ofReal (1 / |cos φ|) := by
  have hc : 0 < |cos φ| := abs_pos.2 hφ
  refine volume_le_of_slices hA hP fun yy => ?_
  set m := c - 1 / 2 - yy * sin φ with hm
  calc volume {x : ℝ | !₂[x, yy] ∈ A}
      ≤ volume (Icc (m / cos φ - 1 / (2 * |cos φ|)) (m / cos φ + 1 / (2 * |cos φ|))) := by
        refine measure_mono fun x hx => ?_
        have h := hstrip _ hx
        rw [inner_vec_u] at h
        have habs : |x * cos φ - m| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith [h.1, h.2]
        have hx' : |x - m / cos φ| ≤ 1 / (2 * |cos φ|) := by
          have e : x - m / cos φ = (x * cos φ - m) / cos φ := by field_simp
          rw [e, abs_div, div_le_div_iff₀ hc (by positivity)]
          nlinarith
        rw [abs_le] at hx'
        exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    _ = ENNReal.ofReal (1 / |cos φ|) := by
        rw [Real.volume_Icc]; congr 1; field_simp; ring

theorem prop334a_abs_cos_be (t : ℝ) : |cos (be t)| = |sin t| := by
  rw [show be t = t + π / 2 by rfl, cos_add_pi_div_two, abs_neg]

theorem prop334a_abs_cos_al (θ t : ℝ) : |cos (al θ t)| = |sin (θ - t)| := by
  rw [show al θ t = π / 2 - (θ - t) by simp only [al]; ring, cos_pi_div_two_sub]

/-- **Proposition 3.3.4(a)** (Strip.) If `S ∈ S(Θ)` and `t ∈ Θ` with `sin t ≠ 0 ≠ sin(θ − t)`,
then `|S| ≤ 1/|sin t| + 1/|sin(θ − t)|`. -/
theorem prop334a {θ : ℝ} {Θ : Set ℝ} {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) {t : ℝ} (ht : t ∈ Θ)
    (h1 : sin t ≠ 0) (h2 : sin (θ - t) ≠ 0) :
    volume S ≤ ENNReal.ofReal (1 / |sin t| + 1 / |sin (θ - t)|) := by
  obtain ⟨hc, hP, hfit⟩ := hS
  obtain ⟨y, hy⟩ := hfit t ht
  rw [hallAt_eq_union] at hy
  have hmS := hc.measurableSet
  have hmeas : ∀ (φ c : ℝ), MeasurableSet {p : ℝ² | c - 1 ≤ ⟪p, u φ⟫ ∧ ⟪p, u φ⟫ ≤ c} :=
    fun φ c => ((isClosed_le continuous_const (continuous_inner_u φ)).inter
      (isClosed_le (continuous_inner_u φ) continuous_const)).measurableSet
  set A := S ∩ {p : ℝ² | ⟪y, u (be t)⟫ - 1 ≤ ⟪p, u (be t)⟫ ∧ ⟪p, u (be t)⟫ ≤ ⟪y, u (be t)⟫}
  set B := S ∩ {p : ℝ² | ⟪y, u (al θ t)⟫ - 1 ≤ ⟪p, u (al θ t)⟫ ∧
    ⟪p, u (al θ t)⟫ ≤ ⟪y, u (al θ t)⟫}
  have hsub : S ⊆ A ∪ B := by
    intro p hp
    rcases hy hp with h | h
    · exact Or.inl ⟨hp, h.1, h.2.1⟩
    · exact Or.inr ⟨hp, h.1, h.2.1⟩
  have hA : volume A ≤ ENNReal.ofReal (1 / |sin t|) := by
    rw [← prop334a_abs_cos_be]
    refine prop334a_strip_volume_le (hmS.inter (hmeas _ _)) (inter_subset_left.trans hP)
      ?_ (c := ⟪y, u (be t)⟫) (fun p hp => hp.2)
    rw [← abs_ne_zero, prop334a_abs_cos_be, abs_ne_zero]; exact h1
  have hB : volume B ≤ ENNReal.ofReal (1 / |sin (θ - t)|) := by
    rw [← prop334a_abs_cos_al θ t]
    refine prop334a_strip_volume_le (hmS.inter (hmeas _ _)) (inter_subset_left.trans hP)
      ?_ (c := ⟪y, u (al θ t)⟫) (fun p hp => hp.2)
    rw [← abs_ne_zero, prop334a_abs_cos_al, abs_ne_zero]; exact h2
  calc volume S ≤ volume (A ∪ B) := measure_mono hsub
    _ ≤ volume A + volume B := measure_union_le A B
    _ ≤ ENNReal.ofReal (1 / |sin t|) + ENNReal.ofReal (1 / |sin (θ - t)|) := add_le_add hA hB
    _ = ENNReal.ofReal (1 / |sin t| + 1 / |sin (θ - t)|) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **Proposition 3.3.4(a)**, in particular: `µ*_I ≤ 2/sin(θ/2)` for `0 < θ < π`. -/
theorem prop334a_muI {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    muI θ ≤ ENNReal.ofReal (2 / sin (θ / 2)) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine iSup₂_le fun S hS => ?_
  have h := prop334a (Θ := Icc 0 θ) hS (t := θ / 2) ⟨by linarith, by linarith⟩ hs.ne'
    (by rw [show θ - θ / 2 = θ / 2 by ring]; exact hs.ne')
  rw [show θ - θ / 2 = θ / 2 by ring, abs_of_pos hs] at h
  rw [show 2 / sin (θ / 2) = 1 / sin (θ / 2) + 1 / sin (θ / 2) by ring]
  exact h

end AngledSofa.Paper
