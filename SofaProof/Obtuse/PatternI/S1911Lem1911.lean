import SofaProof.Obtuse.PatternI.S1911Eq1913
import SofaProof.Obtuse.PatternI.S1959Lem1954

/-!
# Lemma 19.1.1 (contact points)

`Lem1911 θ` (`S1959Lem1954.lean`): for a tight regular cap, `V_R, V_L ∉ N(K)`, and every point
`p ∈ ∂K` with `0 < p₂ < 1` is not in `N(K)`.

The printed proof: "Except at the top normal, regularity makes every supporting face with normal
in `J` a point. Tightness therefore puts each of these points outside `N(K)`. A boundary point
with `0 < p₂ < 1` has an outer normal in `J ∖ {π/2}`, because `K = P ∩ ⋂_{ψ ∈ J} H_K(ψ)`."
For `V_R` and `V_L` we use Lemma 20.5.1 (`lem2051`): `V_R ∈ e_K(α(0))`, `V_L ∈ e_K(β(θ))`.

## Main statements

* `not_mem_nicheI_of_mem_edge`: on a face with normal in `J ∖ {π/2}`, no point is in `N(K)`.
* `exists_mem_edge_of_mem_frontier`: a boundary point inside the open strip has an outer normal
  in `J`.
* `lem1911 : ∀ θ, π/2 < θ → θ ≤ θc → Lem1911 θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse C2076 Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem vRI_eq_VR (K : Set ℝ²) : vRI K = VR K := rfl

theorem vLI_eq_VL (K : Set ℝ²) : vLI K = VL K := rfl

/-- **Faces off the top normal are contact points**: for a tight regular cap and
`ψ ∈ J ∖ {π/2}`, no point of `e_K(ψ)` lies in `N(K)`. -/
theorem not_mem_nicheI_of_mem_edge (hT : IsTight θ K) (hR : IsRegularCapI θ K) {ψ : ℝ}
    (hψ : ψ ∈ Jθ θ \ {π / 2}) {p : ℝ²} (hp : p ∈ edge K ψ) : p ∉ nicheI θ K := by
  have hKc := hR.isCap.isCompact
  have hne := hR.isCap.nonempty
  have hsing := edge_eq_singleton hKc hne hR.isCap.convex
    (edgeLength_eq_zero_of_ac hKc hne hR.ac hψ)
  obtain ⟨q, ⟨hqK, hqN⟩, hqu⟩ := hT ψ hψ.1
  have hq : q ∈ edge K ψ := ⟨hqK, hqu⟩
  rw [hsing] at hp hq
  rw [mem_singleton_iff] at hp hq
  rw [hp, ← hq]
  exact hqN

/-- **A boundary point inside the open strip has an outer normal in `J`**, because
`K = P ∩ ⋂_{ψ ∈ J} H_K(ψ)`. -/
theorem exists_mem_edge_of_mem_frontier (hK : IsCapI θ K) (hθ : 0 ≤ θ) {p : ℝ²}
    (hp : p ∈ frontier K) (hp0 : 0 < p 1) (hp1 : p 1 < 1) : ∃ ψ ∈ Jθ θ, p ∈ edge K ψ := by
  have hKc := hK.isCompact
  have hpK : p ∈ K := hKc.isClosed.frontier_subset hp
  by_contra hno
  push Not at hno
  have hlt : ∀ ψ ∈ Jθ θ, ⟪p, u ψ⟫ < supportFn K ψ := fun ψ hψ =>
    lt_of_le_of_ne (le_supportFn hKc hpK ψ) fun he => hno ψ hψ ⟨hpK, he⟩
  -- the minimum gap over the compact arc `J`
  have hcont : ContinuousOn (fun ψ => supportFn K ψ - ⟪p, u ψ⟫) (Jθ θ) :=
    ((continuous_supportFn hKc hK.nonempty).sub (continuous_const.inner continuous_u)).continuousOn
  obtain ⟨ψ₀, hψ₀, hmin⟩ := (isCompact_Icc : IsCompact (Jθ θ)).exists_isMinOn
    ⟨π / 2, pi_div_two_mem_Jθ hθ⟩ hcont
  set ε := min (supportFn K ψ₀ - ⟪p, u ψ₀⟫) (min (p 1) (1 - p 1))
  have hε : 0 < ε := lt_min (by linarith [hlt ψ₀ hψ₀]) (lt_min hp0 (by linarith))
  have hball : ball p ε ⊆ K := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hzu : ∀ ψ, |⟪z - p, u ψ⟫| ≤ ‖z - p‖ := fun ψ => by
      have := abs_real_inner_le_norm (z - p) (u ψ); rwa [norm_u, mul_one] at this
    have h2 : |z 1 - p 1| < min (p 1) (1 - p 1) := by
      have := hzu (π / 2)
      rw [inner_u_pi_div_two, PiLp.sub_apply] at this
      exact this.trans_lt (hz.trans_le (min_le_right _ _))
    rw [hK.eq_iInter]
    refine ⟨?_, mem_iInter₂.2 fun ψ hψ => ?_⟩
    · rw [abs_lt] at h2
      constructor <;> linarith [min_le_left (p 1) (1 - p 1), min_le_right (p 1) (1 - p 1)]
    · show ⟪z, u ψ⟫ ≤ supportFn K ψ
      have h3 : ⟪z - p, u ψ⟫ < supportFn K ψ₀ - ⟪p, u ψ₀⟫ :=
        (le_abs_self _).trans_lt ((hzu ψ).trans_lt (hz.trans_le (min_le_left _ _)))
      have h4 : supportFn K ψ₀ - ⟪p, u ψ₀⟫ ≤ supportFn K ψ - ⟪p, u ψ⟫ := hmin hψ
      rw [inner_sub_left] at h3
      linarith
  have hint : p ∈ interior K := mem_interior.2 ⟨ball p ε, hball, isOpen_ball, mem_ball_self hε⟩
  exact hp.2 hint

/-- **Lemma 19.1.1** (the parts used in Section 19.5), for `π/2 < θ < π`. -/
theorem lem1911_of_lt_pi (h1 : π / 2 < θ) (h2 : θ < π) : Lem1911 θ := by
  intro K hT hR
  have hθ : 0 < θ := by linarith [pi_pos]
  have hK := hR.isCap
  obtain ⟨-, hVR, hVL, -, -⟩ := lem2051 θ h1 h2 K hK hR.grounded
  have hα0 : al θ 0 ∈ Jθ θ \ {π / 2} := ⟨al_mem_Jθ ⟨le_rfl, hθ.le⟩, by
    simp only [al, mem_singleton_iff]; linarith⟩
  have hβθ : be θ ∈ Jθ θ \ {π / 2} := ⟨be_mem_Jθ ⟨hθ.le, le_rfl⟩, by
    simp only [be, mem_singleton_iff]; linarith⟩
  refine ⟨not_mem_nicheI_of_mem_edge hT hR hα0 hVR, not_mem_nicheI_of_mem_edge hT hR hβθ hVL,
    fun p hp hp0 hp1 => ?_⟩
  obtain ⟨ψ, hψ, hpe⟩ := exists_mem_edge_of_mem_frontier hK hθ.le hp hp0 hp1
  refine not_mem_nicheI_of_mem_edge hT hR ⟨hψ, fun he => ?_⟩ hpe
  rw [mem_singleton_iff] at he
  have := hpe.2
  rw [he] at this
  change ⟪p, u (π / 2)⟫ = supportFn K (π / 2) at this
  rw [inner_u_pi_div_two, hK.supp_top] at this
  linarith

/-- **Lemma 19.1.1** for `π/2 < θ ≤ θc`. -/
theorem lem1911 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Lem1911 θ := fun _ h1 hc =>
  lem1911_of_lt_pi h1 (hc.trans_lt (θc_lt_θq.trans θq_lt_pi))

end AngledSofa.Obtuse.PatternI
