import SofaProof.Acute.Defect

/-!
# Proposition 7.2.3, the geometric part: Lemma 7.2.1 in graph form

This file bounds the niche side `τ_K(α(t))` of a polygon cap by three intervals on the inner
`α(t)`-line, as in Lemmas 7.2.1 and 7.2.2 of the paper. A point of the side survives both
neighboring wedges `W_K(t ± δ)`. Here each neighbor `t ± δ` is a mesh point or an endpoint
`0`, `ω` of the mesh, whose wedge misses the fan, as in the proof of Proposition 7.2.3. Hence
the point lies in one of

* the initial segment protected by the preceding inner `β`-wall (`H^d(t − δ)`, length `ℓ⁻`),
* the initial segment protected by the next inner `β`-wall (`H^d(t + δ)`, length `ℓ⁺`),
* the interval between the two neighboring inner `α`-walls (`H^b(t ± δ)`).

We work in the graph picture of `PolyGraph.lean`: over the abscissa `x`, the point of the inner
`α(t)`-line is `(x, ℓ_{α(t), h(α(t)) − 1}(x))`, and its tangential coordinate
`μ(x) = p · v_{α(t)}` (`tang`) is affine in `x` with slope `−1/sin α(t)`. Each of the walls
cuts the line in a half-line in `μ`. Instead of the arm lengths, the endpoints are written
through the support values; `P723Arms.lean` compares them with the arms.

## Main statements

* `inner_pt_u`, `lineFn_le_lineFn_iff_tang`, `lineFn_le_lineFn_iff_tang'`: the comparison of a
  wall with the inner `α`-line, in the tangential coordinate.
* `volume_tang_Icc_le`: an interval of `μ` has `x`-measure `sin α · length`.
* `actR_cover`: the covering of the niche side by the three intervals.
* `tauH_al_le`: `τ(α(t)) ≤ (μ₀ − μ_L)⁺ + (μ₀ − μ_R)⁺ + (B_S − A_S)⁺`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace P723

/-! ## The tangential coordinate on a line -/

/-- The tangential coordinate `p · v_a` of the point `p = (x, ℓ_{a,c}(x))` of the line
`ℓ(a, c) = {p · u_a = c}`. -/
def tang (a c x : ℝ) : ℝ := (c * cos a - x) / sin a

theorem inner_pt_u {a : ℝ} (ha : 0 < sin a) (c x s : ℝ) :
    ⟪(!₂[x, lineFn a c x] : ℝ²), u s⟫ = c * cos (s - a) + tang a c x * sin (s - a) := by
  rw [inner_u_decomp, vec_coord_zero, vec_coord_one]
  simp only [lineFn, tang, cos_sub, sin_sub]
  have hs : sin a ≠ 0 := ha.ne'
  field_simp
  linear_combination (-(c * sin s)) * sin_sq_add_cos_sq a

/-- A wall `ℓ(s, c')` is below the line `ℓ(a, c)` at `x` iff the point of `ℓ(a, c)` over `x`
is on the safe side `{p · u_s ≥ c'}`. -/
theorem lineFn_le_lineFn_iff_tang {a s : ℝ} (ha : 0 < sin a) (hs : 0 < sin s) (c c' x : ℝ) :
    lineFn s c' x ≤ lineFn a c x ↔ c' ≤ c * cos (s - a) + tang a c x * sin (s - a) := by
  have := lineFn_le_iff hs c' (!₂[x, lineFn a c x] : ℝ²)
  rw [vec_coord_zero, vec_coord_one] at this
  rw [this, inner_pt_u ha]

theorem lineFn_le_lineFn_iff_tang' {a s : ℝ} (ha : 0 < sin a) (hs : 0 < sin s) (c c' x : ℝ) :
    lineFn a c x ≤ lineFn s c' x ↔ c * cos (s - a) + tang a c x * sin (s - a) ≤ c' := by
  have := le_lineFn_iff hs c' (!₂[x, lineFn a c x] : ℝ²)
  rw [vec_coord_zero, vec_coord_one] at this
  rw [this, inner_pt_u ha]

/-- An interval of the tangential coordinate has `x`-measure `sin a` times its length. -/
theorem volume_tang_Icc_le {a : ℝ} (ha : 0 < sin a) (c A B : ℝ) :
    volume {x | A ≤ tang a c x ∧ tang a c x ≤ B} ≤ ENNReal.ofReal (sin a * (B - A)) := by
  have hsub : {x | A ≤ tang a c x ∧ tang a c x ≤ B} ⊆
      Icc (c * cos a - B * sin a) (c * cos a - A * sin a) := by
    rintro x ⟨h1, h2⟩
    simp only [tang] at h1 h2
    rw [le_div_iff₀ ha] at h1
    rw [div_le_iff₀ ha] at h2
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-! ## The covering of the niche side -/

section Cover

variable {θ ω : ℝ} {Θ : Finset ℝ} (hP : PolySetupθ θ ω Θ) (h : ℝ → ℝ) {t δ : ℝ}

/-- `μ₀`: the tangential coordinate of the inner corner `q(t)` on the inner `α(t)`-line. -/
def mu0 (θ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (h (be t) - 1 - (h (al θ t) - 1) * cos θ) / sin θ

/-- `μ_L`: where the preceding inner `β`-wall crosses the inner `α(t)`-line. -/
def muL (θ : ℝ) (h : ℝ → ℝ) (t δ : ℝ) : ℝ :=
  (h (be (t - δ)) - 1 - (h (al θ t) - 1) * cos (θ - δ)) / sin (θ - δ)

/-- `μ_R`: where the next inner `β`-wall crosses the inner `α(t)`-line. -/
def muR (θ : ℝ) (h : ℝ → ℝ) (t δ : ℝ) : ℝ :=
  (h (be (t + δ)) - 1 - (h (al θ t) - 1) * cos (θ + δ)) / sin (θ + δ)

/-- `B_S`: where the preceding inner `α`-wall crosses the inner `α(t)`-line. -/
def muSB (θ : ℝ) (h : ℝ → ℝ) (t δ : ℝ) : ℝ :=
  ((h (al θ t) - 1) * cos δ - (h (al θ (t - δ)) - 1)) / sin δ

/-- `A_S`: where the next inner `α`-wall crosses the inner `α(t)`-line. -/
def muSA (θ : ℝ) (h : ℝ → ℝ) (t δ : ℝ) : ℝ :=
  (h (al θ (t + δ)) - 1 - (h (al θ t) - 1) * cos δ) / sin δ

include hP

theorem sin_al_pos_of_mem_or {u : ℝ} (hu : u ∈ Θ ∨ u = ω) : 0 < sin (al θ u) := by
  rcases hu with hu | hu
  · exact hP.sin_al_pos hu
  · rw [hu]; exact hP.sin_pos_fan (al_mem_fanθFin θ ω)

theorem sin_be_pos_of_mem_or {u : ℝ} (hu : u ∈ Θ ∨ u = 0) : 0 < sin (be u) := by
  rcases hu with hu | hu
  · exact hP.sin_be_pos hu
  · rw [hu, be_zero, sin_pi_div_two]; exact one_pos

/-- **The covering (Lemma 7.2.1).** Off the finite tie set, a point of the niche side with
normal `α(t)` lies in one of the three intervals of the tangential coordinate. The neighbors
`t ± δ` are mesh points or the endpoints `0`, `ω`. -/
theorem actR_cover (ht : t ∈ Θ) (hδ : 0 < δ) (hm : t - δ ∈ Θ ∨ t - δ = 0)
    (hp : t + δ ∈ Θ ∨ t + δ = ω) {x : ℝ}
    (hx : x ∈ actRθ θ Θ hP.nonempty h (al θ t) ∩ posRθ θ ω Θ hP.nonempty h)
    (hxt : x ∉ tieAllθ θ ω Θ h) :
    (muL θ h t δ ≤ tang (al θ t) (h (al θ t) - 1) x ∧
        tang (al θ t) (h (al θ t) - 1) x ≤ mu0 θ h t) ∨
      (muR θ h t δ ≤ tang (al θ t) (h (al θ t) - 1) x ∧
        tang (al θ t) (h (al θ t) - 1) x ≤ mu0 θ h t) ∨
      (muSA θ h t δ ≤ tang (al θ t) (h (al θ t) - 1) x ∧
        tang (al θ t) (h (al θ t) - 1) x ≤ muSB θ h t δ) := by
  obtain ⟨hR, hpos⟩ := hx
  have hR' : roofRθ θ Θ hP.nonempty h x = lineFn (al θ t) (h (al θ t) - 1) x := hR
  have hpos' : floorFθ θ ω h x < roofRθ θ Θ hP.nonempty h x := hpos
  have hsθ : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hP.setup.θ_pos
    (by linarith [hP.setup.θ_le, pi_pos])
  have hsa := hP.sin_al_pos ht
  have hsb := hP.sin_be_pos ht
  obtain ⟨ht0, htω⟩ := hP.mem_Θ ht
  have hω := hP.setup.ω_le
  have hθ2 := hP.setup.θ_le
  have hδt : δ ≤ t := by rcases hm with hm | hm <;> [linarith [(hP.mem_Θ hm).1]; linarith]
  have hsd : 0 < sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [pi_pos])
  have hsm : 0 < sin (θ - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [pi_pos])
  have hsp : 0 < sin (θ + δ) := by
    rcases hp with hp | hp
    · have := (hP.mem_Θ hp).2
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  set c := h (al θ t) - 1 with hc
  set μ := tang (al θ t) c x with hμ
  -- the honest side: the roof uses the `α(t)`-line only where it is below the `β(t)`-line
  have honest : μ ≤ mu0 θ h t := by
    have hle : lineFn (al θ t) c x ≤ lineFn (be t) (h (be t) - 1) x := by
      by_contra hlt
      push Not at hlt
      obtain ⟨t', ht', he⟩ := Θ.exists_mem_eq_sup' hP.nonempty
        fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)
      have he' : roofRθ θ Θ hP.nonempty h x =
          min (lineFn (al θ t') (h (al θ t') - 1) x) (lineFn (be t') (h (be t') - 1) x) := he
      rw [hR'] at he'
      by_cases htt : t' = t
      · subst htt
        rw [min_eq_right hlt.le] at he'
        exact hlt.ne he'.symm
      · rcases min_choice (lineFn (al θ t') (h (al θ t') - 1) x)
          (lineFn (be t') (h (be t') - 1) x) with hm' | hm'
        · rw [hm'] at he'
          refine lineFn_ne_11θ hxt (al_mem_diamondθFin ht) (al_mem_diamondθFin ht') ?_ he'
          intro hal
          apply htt
          simp only [al] at hal
          linarith
        · rw [hm'] at he'
          exact lineFn_ne_11θ hxt (al_mem_diamondθFin ht) (be_mem_diamondθFin ht')
            (hP.be_ne_al ht' ht).symm he'
    rw [lineFn_le_lineFn_iff_tang' hsa hsb, show be t - al θ t = θ by simp only [be, al]; ring]
      at hle
    rw [mu0, le_div_iff₀ hsθ]
    linarith
  -- the comparisons with the four neighboring walls
  have hLiff : lineFn (be (t - δ)) (h (be (t - δ)) - 1) x ≤ lineFn (al θ t) c x →
      muL θ h t δ ≤ μ := by
    intro hle
    rw [lineFn_le_lineFn_iff_tang hsa (sin_be_pos_of_mem_or hP (hm.imp id id)),
      show be (t - δ) - al θ t = θ - δ by simp only [be, al]; ring] at hle
    rw [muL, div_le_iff₀ hsm]
    linarith
  have hRiff : lineFn (be (t + δ)) (h (be (t + δ)) - 1) x ≤ lineFn (al θ t) c x →
      0 < sin (be (t + δ)) → muR θ h t δ ≤ μ := by
    intro hle hsb'
    rw [lineFn_le_lineFn_iff_tang hsa hsb',
      show be (t + δ) - al θ t = θ + δ by simp only [be, al]; ring] at hle
    rw [muR, div_le_iff₀ hsp]
    linarith
  have hSBiff : lineFn (al θ (t - δ)) (h (al θ (t - δ)) - 1) x ≤ lineFn (al θ t) c x →
      0 < sin (al θ (t - δ)) → μ ≤ muSB θ h t δ := by
    intro hle hsa'
    rw [lineFn_le_lineFn_iff_tang hsa hsa',
      show al θ (t - δ) - al θ t = -δ by simp only [al]; ring, cos_neg, sin_neg] at hle
    rw [muSB, le_div_iff₀ hsd]
    linarith
  have hSAiff : lineFn (al θ (t + δ)) (h (al θ (t + δ)) - 1) x ≤ lineFn (al θ t) c x →
      muSA θ h t δ ≤ μ := by
    intro hle
    rw [lineFn_le_lineFn_iff_tang hsa (sin_al_pos_of_mem_or hP hp),
      show al θ (t + δ) - al θ t = δ by simp only [al]; ring] at hle
    rw [muSA, div_le_iff₀ hsd]
    linarith
  -- the preceding neighbor
  have hfl : ∀ s ∈ fanθFin θ ω, lineFn s (h s - 1) x < lineFn (al θ t) c x := fun s hs =>
    lt_of_le_of_lt (Finset.le_sup' (fun s => lineFn s (h s - 1) x) hs) (hR' ▸ hpos')
  rcases hm with hm | hm
  · have hmin := Finset.le_sup'
      (fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)) hm
    have hmin' : min (lineFn (al θ (t - δ)) (h (al θ (t - δ)) - 1) x)
        (lineFn (be (t - δ)) (h (be (t - δ)) - 1) x) ≤ lineFn (al θ t) c x := by
      rw [← hR']; exact hmin
    rcases min_le_iff.1 hmin' with hA | hB
    · -- the preceding `α`-wall protects the point; look at the next neighbor
      have hSB := hSBiff hA (hP.sin_al_pos hm)
      rcases hp with hp | hp
      · have hmin2 := Finset.le_sup'
          (fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)) hp
        have hmin2' : min (lineFn (al θ (t + δ)) (h (al θ (t + δ)) - 1) x)
            (lineFn (be (t + δ)) (h (be (t + δ)) - 1) x) ≤ lineFn (al θ t) c x := by
          rw [← hR']; exact hmin2
        rcases min_le_iff.1 hmin2' with hA2 | hB2
        · exact Or.inr (Or.inr ⟨hSAiff hA2, hSB⟩)
        · exact Or.inr (Or.inl ⟨hRiff hB2 (hP.sin_be_pos hp), honest⟩)
      · have hA2 : lineFn (al θ (t + δ)) (h (al θ (t + δ)) - 1) x ≤ lineFn (al θ t) c x := by
          rw [hp]; exact (hfl _ (al_mem_fanθFin θ ω)).le
        exact Or.inr (Or.inr ⟨hSAiff hA2, hSB⟩)
    · exact Or.inl ⟨hLiff hB, honest⟩
  · have hB : lineFn (be (t - δ)) (h (be (t - δ)) - 1) x ≤ lineFn (al θ t) c x := by
      rw [hm, be_zero]; exact (hfl _ (pi_div_two_mem_fanθFin θ ω)).le
    exact Or.inl ⟨hLiff hB, honest⟩

/-- **Lemma 7.2.2, the length count.** The niche side with normal `α(t)` is at most the sum of
the three interval lengths. -/
theorem tauH_al_le (ht : t ∈ Θ) (hδ : 0 < δ) (hm : t - δ ∈ Θ ∨ t - δ = 0)
    (hp : t + δ ∈ Θ ∨ t + δ = ω) :
    tauHθ θ ω Θ hP.nonempty h (al θ t) ≤
      max (mu0 θ h t - muL θ h t δ) 0 + max (mu0 θ h t - muR θ h t δ) 0 +
        max (muSB θ h t δ - muSA θ h t δ) 0 := by
  have hsa := hP.sin_al_pos ht
  set a := al θ t with ha
  set c := h a - 1 with hc
  set A := actRθ θ Θ hP.nonempty h a ∩ posRθ θ ω Θ hP.nonempty h with hA
  set SL := {x | muL θ h t δ ≤ tang a c x ∧ tang a c x ≤ mu0 θ h t} with hSL
  set SR := {x | muR θ h t δ ≤ tang a c x ∧ tang a c x ≤ mu0 θ h t} with hSR
  set SS := {x | muSA θ h t δ ≤ tang a c x ∧ tang a c x ≤ muSB θ h t δ} with hSS
  have hsub : A ⊆ tieAllθ θ ω Θ h ∪ SL ∪ SR ∪ SS := by
    intro x hx
    by_cases hxt : x ∈ tieAllθ θ ω Θ h
    · exact Or.inl (Or.inl (Or.inl hxt))
    rcases actR_cover hP h ht hδ hm hp hx hxt with h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  have hvol : volume A ≤ ENNReal.ofReal (sin a * max (mu0 θ h t - muL θ h t δ) 0) +
      ENNReal.ofReal (sin a * max (mu0 θ h t - muR θ h t δ) 0) +
      ENNReal.ofReal (sin a * max (muSB θ h t δ - muSA θ h t δ) 0) := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · refine (measure_union_le _ _).trans ?_
        rw [volume_tieAllθ hP, zero_add]
        refine (volume_tang_Icc_le hsa c _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hsa.le
      · refine (volume_tang_Icc_le hsa c _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hsa.le
    · refine (volume_tang_Icc_le hsa c _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hsa.le
  have hreal : volume.real A ≤ sin a * max (mu0 θ h t - muL θ h t δ) 0 +
      sin a * max (mu0 θ h t - muR θ h t δ) 0 +
      sin a * max (muSB θ h t δ - muSA θ h t δ) 0 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hvol
  -- the floor terms vanish: the floor meets the `α(t)`-line in finitely many points
  have hF : (actFθ θ ω h a).Finite := finite_floorF_eq hP h (al_mem_diamondθFin ht)
    (c := h a - 1) fun s hs => Or.inl (hP.al_ne_fan ht hs).symm
  have hF0 : volume.real (actFθ θ ω h a ∩ posUθ θ ω Θ h) = 0 := by
    rw [measureReal_def, measure_mono_null inter_subset_left (hF.measure_zero volume),
      ENNReal.toReal_zero]
  have hF1 : 0 ≤ volume.real (actFθ θ ω h a ∩ posRθ θ ω Θ hP.nonempty h) := measureReal_nonneg
  rw [tauHθ, hF0, div_le_iff₀ hsa]
  nlinarith [hreal]

end Cover

end P723

end AngledSofa.Acute
