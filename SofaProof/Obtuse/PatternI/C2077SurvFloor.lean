import SofaProof.Obtuse.PatternI.C2077Prop2072

/-!
# The surviving floor in a `β`-strip (`SurvFloor2075`)

We prove the step `SurvFloor2075` of the proof of Theorem 20.7.5 (`C2076Thm2075.lean`):

"For the other width, every point `z` of the floor edge has `A_z(u) < 0`. Indeed the inner
`α`-wall passes through `p`, while `z₁ ≤ V_{R,1} ≤ p₁`, `h > 0` and `cos(θ − u) > 0`. Thus the
surviving floor lies in the `β`-strip at `u`, giving `ℓ_top ≤ csc u` by Lemma 20.7.3.

We can follow the surviving floor backward while the strips are disjoint. In fact
`ℓ_top ≤ csc v` if `π/2 ≤ v ≤ u`, `B ≥ cos v + s sin v`. For `v ≤ t ≤ u`, testing the supports
at `r` and `V_L` gives `R₀(t) ≥ V_{R,1} − tan((θ − t)/2)`, `L₀(t) ≤ V_{L,1} + csc t`. Here
`1 − cos(u − t) ≤ 1 − cos(θ − t)`. The total reach of the strips from the two ends is at most
`D`, since `s sin t sin(θ − t)(D − csc t − tan((θ − t)/2)) = (1 − cos(θ − t))(B − cos t − s sin t)
≥ 0` by monotonicity of `cos t + s sin t`. Since `ℓ_bot > D`, no surviving point can change
strips before `v`. This proves the claim."

The statement `SurvFloor2075` is the bound on the surviving floor, before Lemma 20.7.3 is applied:
`H¹(S_K ∩ {z₂ = 0}) ≤ csc v`. A surviving floor point `z = (x, 0)` has `A_z(t) ≥ 0` or
`B_z(t) ≥ 0` for every `t`. At `t = u` the first fails. For `v ≤ t ≤ u` the two cannot hold
together (`not_both`, the polynomial form of the displayed identity), so by connectedness of
`[v, u]` the point stays in the `β`-strip, and `B_z(v) ≥ 0` gives `x ≤ V_{L,1} + csc v`.

The inputs are Theorem 20.2.3 (groundedness) and Proposition 20.5.2 (`ℓ_bot > 1/s`).

## Main statements

* `SF2075.hausdorff_floor_le`: a subset of the floor over `[a, b]` has `H¹ ≤ b − a`.
* `SF2075.not_both`: for `v ≤ t ≤ u` the two strips are disjoint on the floor.
* `survFloor2075_of`: `SurvFloor2075`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace SF2075

theorem floor_pt {z : ℝ²} (hz : z 1 = 0) : z = !₂[z 0, 0] := by
  ext i; fin_cases i <;> simp [hz]

/-- A subset of the floor `{z₂ = 0}` over `[a, b]` has one-dimensional measure at most
`b − a`. -/
theorem hausdorff_floor_le {a b : ℝ} (hab : a ≤ b) {A : Set ℝ²}
    (hA : A ⊆ {z | z 1 = 0 ∧ z 0 ∈ Icc a b}) :
    Measure.hausdorffMeasure 1 A ≤ ENNReal.ofReal (b - a) := by
  have hsub : A ⊆ segment ℝ (!₂[a, 0] : ℝ²) !₂[b, 0] := by
    intro z hz
    obtain ⟨hz1, hz0⟩ := hA hz
    rcases eq_or_lt_of_le hab with e | hlt
    · subst e
      have : z = !₂[a, 0] := by
        rw [floor_pt hz1, le_antisymm hz0.2 hz0.1]
      rw [this]; exact left_mem_segment _ _ _
    · have hd : 0 < b - a := by linarith
      refine ⟨(b - z 0) / (b - a), (z 0 - a) / (b - a), div_nonneg (by linarith [hz0.2]) hd.le,
        div_nonneg (by linarith [hz0.1]) hd.le, by field_simp; ring, ?_⟩
      ext i; fin_cases i
      · simp; field_simp; ring
      · simp [hz1]
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [hausdorffMeasure_segment, edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Real.dist_eq]
  simp
  rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]

/-- The displayed identity of the proof:
`sin t · sin(θ − t) − s (sin(θ − t) + (1 − cos(θ − t)) sin t)
  = (1 − cos(θ − t))(−cos θ − cos t − s sin t)`. -/
theorem key_identity (θ t : ℝ) :
    sin t * sin (θ - t) - sin θ * (sin (θ - t) + (1 - cos (θ - t)) * sin t) =
      (1 - cos (θ - t)) * (-cos θ - cos t - sin θ * sin t) := by
  rw [sin_sub, cos_sub]
  linear_combination (-cos t) * sin_sq_add_cos_sq θ + (-cos θ) * sin_sq_add_cos_sq t

/-- The algebra of the disjointness of the strips: with `σ = sin t`, `τ = sin(θ − t)`,
`κ = cos(θ − t)`, `γ = cos(u − t)`, the `α`-test against `r` and the `β`-test against `V_L` at a
floor point `x` are incompatible with `s (p₁ − V_{L,1}) > 1`. -/
theorem alg_not_both {s c co σ τ κ γ x p0 L h : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hγ : κ ≤ γ) (hh : 0 ≤ h)
    (hid : σ * τ - s * (τ + (1 - κ) * σ) = (1 - κ) * (-c - co - s * σ))
    (hmono : co + s * σ ≤ -c) (hA : p0 * τ + h * κ + γ - 1 ≤ x * τ) (hB : x * σ ≤ L * σ + 1)
    (hls : 1 < s * (p0 - L)) : False := by
  have hxα : (p0 * τ + κ - 1) * σ ≤ x * τ * σ :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hh hκ]) hσ.le
  have hxβ := mul_le_mul_of_nonneg_right hB hτ.le
  have h3 : (p0 - L) * σ * τ ≤ τ + (1 - κ) * σ := by nlinarith
  have h4 : 0 ≤ (1 - κ) * (-c - co - s * σ) := mul_nonneg (by linarith) (by linarith)
  have h5 : s * ((p0 - L) * σ * τ) ≤ σ * τ := by nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]
  have hst2 : 0 < σ * τ := mul_pos hσ hτ
  nlinarith

variable {θ : ℝ} {K : Set ℝ²}

/-- `p₁ ≥ V_{R,1}` for the upper end `p` of the end face. -/
theorem floorR_le_p0 (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    floorR K ≤ vtxP K (al θ 0) 0 := by
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hKc := hK.isCompact
  have hpe : vtxP K (al θ 0) ∈ edge K (al θ 0) := vtxP_mem_edge hKc hK.nonempty _
  have hVR : VR K ∈ edge K (al θ 0) := P2052.VR_edge h0 hπ hK hg
  have hle := inner_v_le_edgeMax hKc hVR
  rw [← inner_vtxP_v K (al θ 0)] at hle
  have e1 := congrArg (fun z : ℝ² => z 0) (eq_of_mem_edge hpe)
  have e2 := congrArg (fun z : ℝ² => z 0) (eq_of_mem_edge hVR)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, v_coord_zero,
    L2066.cos_al, L2066.sin_al, sub_zero] at e1 e2
  have hVR0 : VR K 0 = floorR K := by simp [VR]
  rw [hVR0] at e2
  rw [e1, e2]
  nlinarith

/-- The `β`-test against `V_L`: a floor point with `B_z(t) ≥ 0` has `x sin t ≤ V_{L,1} sin t + 1`. -/
theorem beta_test (hK : IsCapI θ K) (hg : IsGrounded K) {z : ℝ²} (hz1 : z 1 = 0) {t : ℝ}
    (hB : 0 ≤ Bval K z t) : z 0 * sin t ≤ floorL K * sin t + 1 := by
  have hb := le_supportFn hK.isCompact (P2052.VL_mem hK hg) (be t)
  unfold Bval at hB
  rw [L2066.inner_be] at hB hb
  have hVL0 : VL K 0 = floorL K := by simp [VL]
  have hVL1 : VL K 1 = 0 := by simp [VL]
  rw [hVL0, hVL1] at hb
  rw [hz1] at hB
  linarith

/-- "Every point `z` of the floor edge has `A_z(u) < 0`. Indeed the inner `α`-wall passes through
`p`, while `z₁ ≤ V_{R,1} ≤ p₁`, `h > 0` and `cos(θ − u) > 0`." -/
theorem aval_neg (hπ : θ < π) {p z : ℝ²} {u₀ : ℝ} (hu : u₀ ∈ Ioo (π / 2) θ)
    (hdmax : supportFn K (al θ u₀) - ⟪p, u (al θ u₀)⟫ = 1) (hh : 0 < p 1) (hz1 : z 1 = 0)
    (hz0 : z 0 ≤ p 0) : Aval θ K z u₀ < 0 := by
  have e : Aval θ K z u₀ = (z 0 - p 0) * sin (θ - u₀) + (0 - p 1) * cos (θ - u₀) := by
    unfold Aval
    rw [L2066.inner_al, hz1]
    have := L2066.inner_al θ u₀ p
    linarith
  have h1' : 0 < sin (θ - u₀) := sin_pos_of_pos_of_lt_pi (by linarith [hu.2])
    (by linarith [hu.1, pi_pos])
  have h2' : 0 < cos (θ - u₀) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hu.2, pi_pos], by linarith [hu.1]⟩
  rw [e]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show z 0 - p 0 ≤ 0 by linarith) h1'.le]

/-- For `v ≤ t ≤ u` the two strips are disjoint on the floor. -/
theorem not_both (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hls : 1 < floorLen K * sin θ) {p z : ℝ²} {u₀ v : ℝ} (hu : u₀ ∈ Ioo (π / 2) θ)
    (hv1 : π / 2 ≤ v) (hp0 : floorR K ≤ p 0) (hh : 0 < p 1) (hrK : p + u (al θ u₀) ∈ K)
    (hcv : cos v + sin θ * sin v ≤ -cos θ) (hz1 : z 1 = 0) {t : ℝ} (htv : v ≤ t) (htu : t ≤ u₀)
    (hAt : 0 ≤ Aval θ K z t) (hBt : 0 ≤ Bval K z t) : False := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hu2 := hu.2
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hτ : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hγ : cos (θ - t) ≤ cos (t - u₀) := by
    rw [← cos_neg (t - u₀), neg_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hmono : cos t + sin θ * sin t ≤ -cos θ := by
    have hc1 : cos t ≤ cos v :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) htv
    have hs1 : sin t ≤ sin v := by
      rw [← sin_pi_sub t, ← sin_pi_sub v]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    nlinarith
  have hra := le_supportFn hK.isCompact hrK (al θ t)
  rw [inner_add_left, inner_u_u_cos, L2066.inner_al] at hra
  have eα : al θ t - al θ u₀ = t - u₀ := by unfold al; ring
  rw [eα] at hra
  unfold Aval at hAt
  rw [L2066.inner_al, hz1] at hAt
  have hA : p 0 * sin (θ - t) + p 1 * cos (θ - t) + cos (t - u₀) - 1 ≤
      z 0 * sin (θ - t) := by linarith
  have hB := beta_test hK hg hz1 hBt
  have h6 : 1 < sin θ * (p 0 - floorL K) := by unfold floorLen at hls; nlinarith
  exact alg_not_both hs hst hτ hκ (cos_le_one _) hγ hh.le (key_identity θ t) hmono hA hB h6

end SF2075

open SF2075 P2072 in
/-- **The surviving floor in a `β`-strip** (proof of Theorem 20.7.5), from Theorem 20.2.3 and
Proposition 20.5.2. -/
theorem survFloor2075_of (h2023 : Thm2023) (h2052 : Prop2052) : SurvFloor2075 := by
  intro θ h0 h1 K S u₀ hA v hv1 hv2 hcond
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hπ
  have hK := hA.unsep.cap
  have hKc := hK.isCompact
  obtain ⟨-, hg, -, -⟩ := h2023 θ h0 h1 K hA.seq
  obtain ⟨hlen, -, -⟩ := (h2052 θ h0 h1).2.2 K hK hg hA.unsep.area
  have hls : 1 < floorLen K * sin θ := by rw [div_lt_iff₀ hs] at hlen; exact hlen
  have hu := hA.mem
  have hu2 := hu.2
  have hp0 := floorR_le_p0 h0 hπ hK hg
  have hrK : vtxP K (al θ 0) + u (al θ u₀) ∈ K :=
    edge_subset K _ (by rw [hA.chord]; exact mem_singleton _)
  have hsv : 0 < sin v := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hsub : (K \ nicheI θ K) ∩ {z | z 1 = 0} ⊆
      {z | z 1 = 0 ∧ z 0 ∈ Icc (floorL K) (floorL K + 1 / sin v)} := by
    rintro z ⟨⟨hzK, hzN⟩, hz1⟩
    have hz1' : z 1 = 0 := hz1
    have hzK' : (!₂[z 0, 0] : ℝ²) ∈ K := by rw [← floor_pt hz1']; exact hzK
    have hxL : floorL K ≤ z 0 := P2052.sliceL_le hKc hzK'
    have hxR : z 0 ≤ floorR K := P2052.le_sliceR hKc hzK'
    have hsurv : ∀ t ∈ Icc 0 θ, 0 ≤ Aval θ K z t ∨ 0 ≤ Bval K z t := by
      intro t ht
      by_contra hcon
      push Not at hcon
      obtain ⟨hA', hB'⟩ := hcon
      unfold Aval at hA'
      unfold Bval at hB'
      exact hzN (mem_iUnion₂.2 ⟨t, ht,
        ⟨(show ⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 by linarith),
         (show ⟪z, u (be t)⟫ < supportFn K (be t) - 1 by linarith)⟩⟩)
    have hAu := aval_neg hπ hu hA.dmax hA.high hz1' (hxR.trans hp0)
    have hBu : 0 ≤ Bval K z u₀ :=
      (hsurv u₀ ⟨by linarith [hu.1, pi_pos], hu2.le⟩).resolve_left (not_le.2 hAu)
    have hBv : 0 ≤ Bval K z v := by
      rcases hcond with e | hcv
      · rw [e]; exact hBu
      · have hcv' : cos v + sin θ * sin v ≤ -cos θ := by rwa [sin_sub_pi_div_two] at hcv
        by_contra hBv
        have hAv : 0 ≤ Aval θ K z v :=
          (hsurv v ⟨by linarith [pi_pos], by linarith⟩).resolve_right hBv
        have hcA : IsClosed {t | 0 ≤ Aval θ K z t} :=
          isClosed_le continuous_const (continuous_aval hK z)
        have hcB : IsClosed {t | 0 ≤ Bval K z t} :=
          isClosed_le continuous_const (continuous_bval hK z)
        have hcover : Icc v u₀ ⊆ {t | 0 ≤ Aval θ K z t} ∪ {t | 0 ≤ Bval K z t} :=
          fun t ht => hsurv t ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
        obtain ⟨t, ht, hAt, hBt⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hcA hcB
          hcover ⟨v, ⟨le_rfl, hv2⟩, hAv⟩ ⟨u₀, ⟨hv2, le_rfl⟩, hBu⟩
        exact not_both h0 hπ hK hg hls hu hv1 hp0 hA.high hrK hcv' hz1' ht.1 ht.2 hAt hBt
    have hxv := beta_test hK hg hz1' hBv
    refine ⟨hz1', hxL, ?_⟩
    have : z 0 - floorL K ≤ 1 / sin v := by rw [le_div_iff₀ hsv]; linarith
    linarith
  have hfl := hausdorff_floor_le (by have := one_div_pos.2 hsv; linarith) hsub
  rwa [add_sub_cancel_left] at hfl

end AngledSofa.Obtuse.PatternI.C2076
