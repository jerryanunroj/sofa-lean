import SofaProof.Acute.Eq12PenPush
import SofaProof.Acute.Eq12PenSelect

/-!
# Total defect of penalized maximizers (Proposition 12.2.4)

* `penaltyθ_sub_le`: the variation bound (12.2) of Lemma 12.2.3: if a variation changes the
  sampled supports by at most `r(ξ)`, the penalty increases by at most
  `δ_n ∑ (2 η_n r(ξ) + r(ξ)²)`;
* `defectθ_le_of_push`: a family of admissible pushes with penalty increase `aε + bε²` gives
  `d_K(φ) ≤ a`;
* `defectθ_le_floating`: `d_K(φ) ≤ 4 δ η` at a floating normal;
* `defectθ_le_pinned`: `d_K(φ) ≤ 4 ω L η` at a pinned normal, `L = 2R + 1 + c_{θ,ω}`;
* `prop1224 : Prop1224` and `thm1231Defect : Thm1231Defect`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ ω : ℝ}

/-! ## Elementary bounds -/

lemma norm_le_abs_add_abs (w : ℝ²) : ‖w‖ ≤ |w 0| + |w 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  rw [show |w 0| + |w 1| = Real.sqrt ((|w 0| + |w 1|) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1)]

lemma abs_inner_u_le_norm (w : ℝ²) (s : ℝ) : |⟪w, u s⟫| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm w (u s)
  rwa [norm_u, mul_one] at this

lemma cwθ_nonneg (hs : Setup θ ω) : 0 ≤ cwθ θ ω := by
  unfold cwθ
  split_ifs with hlt
  · have hsε : 0 < sin (θ - ω) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
    positivity
  · norm_num

lemma preimage_sub_neg_eq_image (S : Set ℝ²) (w : ℝ²) :
    (fun p => p - -w) ⁻¹' S = (fun p => p + -w) '' S := by
  ext p
  constructor
  · intro hp
    exact ⟨p - -w, hp, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    show x + -w - -w ∈ S
    simpa using hx

/-- A slope bound at `0⁺` bounds the derivative. -/
lemma le_of_hasDerivAt_zero {f : ℝ → ℝ} {d a b : ℝ} (hf : HasDerivAt f d 0)
    (hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x - f 0 ≤ a * x + b * x ^ 2) : d ≤ a := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE 0)
  have hup : Tendsto (fun x : ℝ => a + b * x) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous fun x : ℝ => a + b * x := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hs hup ?_
  filter_upwards [hle, self_mem_nhdsWithin] with x hx hx0
  have hx0' : 0 < x := hx0
  rw [slope_def_field, sub_zero, div_le_iff₀ hx0']
  nlinarith

/-- At most one sample of an injective sampling hits a given normal. -/
lemma sum_ite_eq_le {S : Finset ℝ} {g : ℝ → ℝ} (hg : Function.Injective g) (φ : ℝ) {c : ℝ}
    (hc : 0 ≤ c) : ∑ t ∈ S, (if g t = φ then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.filter fun t => g t = φ).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => hg ?_
    rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
  have : ((S.filter fun t => g t = φ).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith

lemma al_injective (θ : ℝ) : Function.Injective (al θ) := fun a b h => by
  simp only [al] at h; linarith

lemma be_injective : Function.Injective be := fun a b h => by
  simp only [be] at h; linarith

/-! ## The variation bound (12.2) -/

/-- **The variation bound (12.2)** of Lemma 12.2.3: if the sampled supports of `K₀` differ from
those of `K` by at most `r(ξ)`, and those of `K` from those of `K*` by at most `η`, then
`P_n(K₀) − P_n(K) ≤ δ_n ∑_{t ∈ Θ_n} ∑_{ξ ∈ {α(t), β(t)}} (2 η r(ξ) + r(ξ)²)`. -/
theorem penaltyθ_sub_le (hω : 0 ≤ ω) (n : ℕ) {Kstar K K0 : Set ℝ²} {η : ℝ} (r : ℝ → ℝ)
    (hr : ∀ t ∈ uniformAngles ω n,
      |supportFn K0 (al θ t) - supportFn K (al θ t)| ≤ r (al θ t) ∧
        |supportFn K0 (be t) - supportFn K (be t)| ≤ r (be t))
    (hη : ∀ ξ, |supportFn K ξ - supportFn Kstar ξ| ≤ η) :
    penaltyθ θ ω n Kstar K0 - penaltyθ θ ω n Kstar K ≤
      ω / n * ∑ t ∈ uniformAngles ω n, ((2 * η * r (al θ t) + r (al θ t) ^ 2) +
        (2 * η * r (be t) + r (be t) ^ 2)) := by
  have key : ∀ A0 A c ρ : ℝ, |A0 - A| ≤ ρ → |A - c| ≤ η →
      (A0 - c) ^ 2 - (A - c) ^ 2 ≤ 2 * η * ρ + ρ ^ 2 := by
    intro A0 A c ρ h1 h2
    have e : (A0 - c) ^ 2 - (A - c) ^ 2 = (A0 - A) ^ 2 + 2 * ((A0 - A) * (A - c)) := by ring
    have h3 : (A0 - A) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : (A0 - A) * (A - c) ≤ ρ * η := by
      calc (A0 - A) * (A - c) ≤ |(A0 - A) * (A - c)| := le_abs_self _
        _ = |A0 - A| * |A - c| := abs_mul _ _
        _ ≤ ρ * η := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    rw [e]; linarith
  unfold penaltyθ
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_)
    (div_nonneg hω (Nat.cast_nonneg n))
  have := key _ _ _ _ (hr t ht).1 (hη _)
  have := key _ _ _ _ (hr t ht).2 (hη _)
  linarith

/-! ## From admissible pushes to the defect -/

section Defect

variable {n : ℕ} (hP : PolySetupθ θ ω (uniformAngles ω n))
include hP

/-- **The first variation** (proof of Proposition 12.2.4): if for all small `ε > 0` the push of
the support at `φ ∈ Θ⋄` by `ε` is dominated by a polygon cap `K₀ ⊆ B` whose penalty exceeds that
of the penalized maximizer `K` by at most `aε + bε²`, then `d_K(φ) ≤ a`. -/
theorem defectθ_le_of_push {Kstar B K : Set ℝ²} (hK : IsPenalMaxθ θ ω n Kstar B K) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω (uniformAngles ω n)) {a b : ℝ}
    (hpush : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ K0, IsPolyCapθ θ ω (uniformAngles ω n) K0 ∧ K0 ⊆ B ∧
      areaHθ θ ω (uniformAngles ω n) hP.nonempty (pushH (supportFn K) φ ε) ≤
        polyAreaθ θ ω (uniformAngles ω n) K0 ∧
      penaltyθ θ ω n Kstar K0 - penaltyθ θ ω n Kstar K ≤ a * ε + b * ε ^ 2) :
    defectθ θ ω (uniformAngles ω n) K φ ≤ a := by
  rw [defectθ, edgeLength_eq_sigmaHθ hP hK.1 hφ, tauθ_eq_tauHθ hP hK.1 hφ]
  refine le_of_hasDerivAt_zero (b := b) (hasDerivAt_areaH_pushθ hP (supportFn K) hφ) ?_
  filter_upwards [hpush] with ε ⟨K0, hK0, hK0B, harea, hpen⟩
  have hmax := hK.2.2 K0 hK0 hK0B
  rw [pushH_zero]
  rw [polyAreaθ_eq_areaHθ hP hK.1.1] at hmax
  linarith

/-- **Proposition 12.2.4, floating normals**: `d_K(φ) ≤ 4 δ_n η` for a penalized maximizer `K`
that lies in `B̄(0, R)`, contains a disc of radius `r`, and keeps a margin `ρ` from the boundary
of `B`, where `η = d_H(K, K*)`. -/
theorem defectθ_le_floating {Kstar B K : Set ℝ²} (hKs : IsCompact Kstar) (hKsne : Kstar.Nonempty)
    (hK : IsPenalMaxθ θ ω n Kstar B K) {R r ρ : ℝ} (hR0 : 0 ≤ R) (hr : 0 < r) (hρ : 0 < ρ)
    {z : ℝ²} (hball : Metric.closedBall z r ⊆ K) (hR : K ⊆ Metric.closedBall 0 R)
    (hmargin : ∀ y ∈ K, Metric.closedBall y ρ ⊆ B) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω (uniformAngles ω n)) (hφF : φ ∉ fanθFin θ ω) :
    defectθ θ ω (uniformAngles ω n) K φ ≤
      4 * (ω / n) * Metric.hausdorffDist K Kstar := by
  have hω := hP.setup.ω_pos
  set Θ := uniformAngles ω n with hΘ
  set η := Metric.hausdorffDist K Kstar with hη
  set h := supportFn K with hh
  have hKc := hK.1.1.isCompact
  have hKne := hK.1.1.nonempty
  have hηb : ∀ ξ, |h ξ - supportFn Kstar ξ| ≤ η := fun ξ =>
    abs_supportFn_sub_le_hausdorffDist hKc hKs hKne hKsne ξ
  have hη0 : 0 ≤ η := Metric.hausdorffDist_nonneg
  have hδ : 0 ≤ ω / n := div_nonneg hω.le (Nat.cast_nonneg n)
  set ε₀ := ρ * r / (2 * (R + 1)) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  refine defectθ_le_of_push hP hK hφ (b := 2 * (ω / n)) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  set K0 := capHθ θ ω Θ (pushH h φ ε) with hK0
  have hpoly : IsPolyCapθ θ ω Θ K0 := isPolyCap_capH_push_floating hP hK.1 hε0.le hφF
  have hsub : K ⊆ K0 := subset_capH_push_floating hP hK.1 hε0.le hφF
  have hfan : ∀ s ∈ fanθFin θ ω, pushH h φ ε s = 1 := by
    intro s hs
    rw [pushH_apply, if_neg (fun e : s = φ => hφF (e ▸ hs)), add_zero]
    rcases mem_fanθFin.1 hs with rfl | rfl
    exacts [hK.1.1.supp_end, hK.1.1.supp_top]
  refine ⟨K0, hpoly, fun x hx => ?_, ?_, ?_⟩
  · -- the pushed polygon stays in the box
    obtain ⟨y, hy, hxy⟩ := exists_near_of_mem_capH_push hP hK.1 hε0.le hr hball hR hx
    refine hmargin y hy (Metric.mem_closedBall.2 (hxy.trans ?_))
    rw [div_le_iff₀ hr]
    have : ε * (2 * (R + 1)) ≤ ρ * r := by
      rw [hε₀, lt_div_iff₀ (by positivity)] at hε1; exact hε1.le
    nlinarith
  · rw [polyAreaθ_eq_areaHθ hP hpoly.1]
    exact areaH_le_areaH_supportFnθ hP (hfan _ (al_mem_fanθFin θ ω))
      (hfan _ (pi_div_two_mem_fanθFin θ ω)) hpoly
  · -- only the support at `φ` moves, by at most `ε`
    have hK0c : IsCompact K0 := isCompact_capHθ hP _
    have hsupp : ∀ s ∈ diamondθFin θ ω Θ,
        |supportFn K0 s - h s| ≤ (fun ξ => if ξ = φ then ε else 0) s := by
      intro s hs
      have h1 : h s ≤ supportFn K0 s := supportFn_mono hK0c hKne hsub s
      have h2 : supportFn K0 s ≤ pushH h φ ε s :=
        supportFn_capH_leθ hP _ hs (hKne.mono hsub)
      rw [pushH_apply] at h2
      simp only
      rw [abs_le]
      split_ifs at h2 ⊢ <;> constructor <;> linarith
    have hpen := penaltyθ_sub_le hω.le n (Kstar := Kstar) (K := K) (K0 := K0)
      (fun ξ => if ξ = φ then ε else 0)
      (fun t ht => ⟨hsupp _ (al_mem_diamondθFin ht), hsupp _ (be_mem_diamondθFin ht)⟩) hηb
    have hterm : ∀ ξ : ℝ, 2 * η * (if ξ = φ then ε else 0) + (if ξ = φ then ε else 0) ^ 2 =
        if ξ = φ then 2 * η * ε + ε ^ 2 else 0 := by
      intro ξ; split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib] at hpen
    have hc : 0 ≤ 2 * η * ε + ε ^ 2 := by positivity
    have h1 := sum_ite_eq_le (S := Θ) (al_injective θ) φ hc
    have h2 := sum_ite_eq_le (S := Θ) be_injective φ hc
    have h3 : ω / n * (∑ t ∈ Θ, (if al θ t = φ then 2 * η * ε + ε ^ 2 else 0) +
        ∑ t ∈ Θ, (if be t = φ then 2 * η * ε + ε ^ 2 else 0)) ≤
        ω / n * (2 * (2 * η * ε + ε ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ
    nlinarith

/-- **Proposition 12.2.4, pinned normals**: `d_K(φ) ≤ 4 ω L η` with `L = 2R + 1 + c_{θ,ω}`,
under the hypotheses of `defectθ_le_floating`. -/
theorem defectθ_le_pinned {Kstar B K : Set ℝ²} (hKs : IsCompact Kstar) (hKsne : Kstar.Nonempty)
    (hK : IsPenalMaxθ θ ω n Kstar B K) {R r ρ : ℝ} (hR0 : 0 ≤ R) (hr : 0 < r) (hρ : 0 < ρ)
    {z : ℝ²} (hball : Metric.closedBall z r ⊆ K) (hR : K ⊆ Metric.closedBall 0 R)
    (hmargin : ∀ y ∈ K, Metric.closedBall y ρ ⊆ B) {φ : ℝ} (hφF : φ ∈ fanθFin θ ω)
    (hσ : 0 < sigmaHθ θ ω (uniformAngles ω n) (supportFn K) φ) :
    defectθ θ ω (uniformAngles ω n) K φ ≤
      4 * ω * (2 * R + 1 + cwθ θ ω) * Metric.hausdorffDist K Kstar := by
  have hs := hP.setup
  have hω := hs.ω_pos
  set Θ := uniformAngles ω n with hΘ
  set η := Metric.hausdorffDist K Kstar with hη
  set h := supportFn K with hh
  set L := 2 * R + 1 + cwθ θ ω with hL
  have hcw := cwθ_nonneg hs
  have hKc := hK.1.1.isCompact
  have hKne := hK.1.1.nonempty
  have hφ : φ ∈ diamondθFin θ ω Θ := mem_diamondθFin_of_fan hφF
  have hηb : ∀ ξ, |h ξ - supportFn Kstar ξ| ≤ η := fun ξ =>
    abs_supportFn_sub_le_hausdorffDist hKc hKs hKne hKsne ξ
  have hη0 : 0 ≤ η := Metric.hausdorffDist_nonneg
  have hδ : 0 ≤ ω / n := div_nonneg hω.le (Nat.cast_nonneg n)
  -- a point of `K` on the upper `φ`-line
  have hφ1 : h φ = 1 := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    exacts [hK.1.1.supp_end, hK.1.1.supp_top]
  obtain ⟨p, hp, hpφ⟩ := exists_supportFn_eq hKc hKne φ
  rw [← hh, hφ1] at hpφ
  have hnormR : ∀ x ∈ K, ∀ s, |⟪x, u s⟫| ≤ R := by
    intro x hx s
    have := abs_inner_u_le_norm x s
    have h2 := Metric.mem_closedBall.1 (hR hx)
    rw [dist_zero_right] at h2
    linarith
  obtain ⟨δp, hδp, hpush⟩ := exists_push_pinnedθ hP hK.1 hφF hσ
  set ε₀ := min δp (min 1 (ρ / (2 * (R + 1) / r + cwθ θ ω + 1))) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hδp (lt_min one_pos (by positivity))
  refine defectθ_le_of_push hP hK hφ (b := 2 * ω * L ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hεδ : ε < δp := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hε1' : ε ≤ 1 := (lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_left _ _))).le
  have hερ : ε * (2 * (R + 1) / r + cwθ θ ω + 1) ≤ ρ := by
    have := lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    exact this.le
  obtain ⟨w, hw, hpoly, harea⟩ := hpush ε ⟨hε0, hεδ⟩
  set hplus := pushH h φ ε with hplus_def
  set K0 := capHθ θ ω Θ (transH hplus (-w)) with hK0
  have hK0eq : K0 = (fun q => q + -w) '' capHθ θ ω Θ hplus := by
    rw [hK0, capH_transHθ hP, preimage_sub_neg_eq_image]
  have hwn : ‖w‖ ≤ cwθ θ ω * ε := (norm_le_abs_add_abs w).trans hw
  have hcapc : IsCompact (capHθ θ ω Θ hplus) := isCompact_capHθ hP _
  have hcont : ∀ x ∈ K, (1 - ε) • x + ε • p ∈ capHθ θ ω Θ hplus := fun x hx =>
    mem_capH_push_of_contract hP hK.1 hε0.le hε1' hp (fun _ => hpφ) hx
  have hcapne : (capHθ θ ω Θ hplus).Nonempty := ⟨_, hcont p hp⟩
  refine ⟨K0, hpoly, fun q hq => ?_, harea, ?_⟩
  · -- the translated polygon stays in the box
    rw [hK0eq] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨y, hy, hxy⟩ := exists_near_of_mem_capH_push hP hK.1 hε0.le hr hball hR hx
    refine hmargin y hy (Metric.mem_closedBall.2 ?_)
    have h1 : dist (x + -w) x = ‖w‖ := by rw [dist_eq_norm]; simp
    have h2 : 2 * R * ε / r ≤ ε * (2 * (R + 1) / r) := by
      rw [mul_div_assoc', show ε * (2 * (R + 1)) = 2 * (R + 1) * ε by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hr.le
    calc dist (x + -w) y ≤ dist (x + -w) x + dist x y := dist_triangle _ _ _
      _ ≤ cwθ θ ω * ε + 2 * R * ε / r := by linarith
      _ ≤ ρ := by nlinarith
  · -- every sampled support moves by at most `Lε`
    have hsupp : ∀ s ∈ diamondθFin θ ω Θ, |supportFn K0 s - h s| ≤ (fun _ => L * ε) s := by
      intro s hs
      rw [hK0eq, supportFn_translate hcapc hcapne]
      have hup : supportFn (capHθ θ ω Θ hplus) s ≤ h s + ε := by
        have := supportFn_capH_leθ hP hplus hs hcapne
        rw [hplus_def, pushH_apply] at this
        split_ifs at this <;> linarith
      have hlow : h s - 2 * R * ε ≤ supportFn (capHθ θ ω Θ hplus) s := by
        obtain ⟨x, hx, hxs⟩ := exists_supportFn_eq hKc hKne s
        have hle := le_supportFn hcapc (hcont x hx) s
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxs] at hle
        have h1 := abs_le.1 (hnormR x hx s)
        have h2 := abs_le.1 (hnormR p hp s)
        rw [hxs] at h1
        nlinarith
      have hw' := abs_le.1 ((abs_inner_u_le_norm (-w) s).trans (by rw [norm_neg]))
      simp only [hL]
      rw [abs_le]
      constructor <;> nlinarith
    have hpen := penaltyθ_sub_le hω.le n (Kstar := Kstar) (K := K) (K0 := K0) (fun _ => L * ε)
      (fun t ht => ⟨hsupp _ (al_mem_diamondθFin ht), hsupp _ (be_mem_diamondθFin ht)⟩) hηb
    simp only [Finset.sum_const, nsmul_eq_mul] at hpen
    have hcard := div_mul_card_le hω.le n
    have hc : 0 ≤ (2 * η * (L * ε) + (L * ε) ^ 2) + (2 * η * (L * ε) + (L * ε) ^ 2) := by
      have : 0 ≤ L := by rw [hL]; linarith
      positivity
    have h3 : ω / n * ((uniformAngles ω n).card *
        ((2 * η * (L * ε) + (L * ε) ^ 2) + (2 * η * (L * ε) + (L * ε) ^ 2))) ≤
        ω * ((2 * η * (L * ε) + (L * ε) ^ 2) + (2 * η * (L * ε) + (L * ε) ^ 2)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard hc
    nlinarith

end Defect

/-! ## Proposition 12.2.4 -/

theorem card_diamondθFin_le (θ ω : ℝ) (Θ : Finset ℝ) :
    ((diamondθFin θ ω Θ).card : ℝ) ≤ 2 * Θ.card + 2 := by
  have h1 : (diamondθFin θ ω Θ).card ≤ 2 * Θ.card + 2 := by
    unfold diamondθFin
    calc (Θ.image (al θ) ∪ Θ.image be ∪ {al θ ω, π / 2}).card
        ≤ (Θ.image (al θ) ∪ Θ.image be).card + ({al θ ω, π / 2} : Finset ℝ).card :=
          Finset.card_union_le _ _
      _ ≤ ((Θ.image (al θ)).card + (Θ.image be).card) + 2 :=
          add_le_add (Finset.card_union_le _ _) Finset.card_le_two
      _ ≤ (Θ.card + Θ.card) + 2 :=
          Nat.add_le_add_right (add_le_add Finset.card_image_le Finset.card_image_le) _
      _ = 2 * Θ.card + 2 := by ring
  exact_mod_cast h1

theorem sum_ite_fan_le (θ ω : ℝ) (Θ : Finset ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ φ ∈ diamondθFin θ ω Θ, (if φ ∈ fanθFin θ ω then c else 0) ≤ 2 * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((diamondθFin θ ω Θ).filter fun φ => φ ∈ fanθFin θ ω).card ≤ 2 := by
    refine (Finset.card_le_card fun φ hφ => (Finset.mem_filter.1 hφ).2).trans ?_
    exact Finset.card_le_two
  have : (((diamondθFin θ ω Θ).filter fun φ => φ ∈ fanθFin θ ω).card : ℝ) ≤ 2 := by
    exact_mod_cast h1
  nlinarith

/-- **Proposition 12.2.4** (total defect): for penalized maximizers `K_n` in a compact box `B`
with `K* ⊆ int B` that converge to the maximizer `K*`, `E_{Θ_n}(K_n) ≤ C η_n` for all large `n`,
with `C = 16 ω + 8 ω (2R + 1 + c_{θ,ω})` where `B ⊆ B̄(0, R)`. -/
theorem prop1224 : Prop1224 := by
  intro θ ω Kstar B hs hmax hBc hint Ks hKs hlim
  have hω := hs.ω_pos
  have hKc := hmax.1.isCompact
  have hKne := hmax.1.nonempty
  obtain ⟨R₁, hR₁⟩ := hBc.isBounded.subset_closedBall 0
  set R := max R₁ 0 with hRdef
  have hRB : B ⊆ Metric.closedBall 0 R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open isOpen_interior hint
  have hvol : volume Kstar ≠ 0 := by
    intro h0
    have h1 := quarter_le_areaθ_of_isMaxCapθ hs hmax
    rw [areaθ, h0, ENNReal.toReal_zero] at h1
    have h2 := ENNReal.toReal_nonneg (a := volume (nicheθ θ ω Kstar))
    linarith
  obtain ⟨z, r, hr, hball⟩ := exists_closedBall_subset hmax.1.convex hvol
  set L := 2 * R + 1 + cwθ θ ω with hL
  have hL0 : 0 ≤ L := by have := cwθ_nonneg hs; rw [hL]; linarith
  refine ⟨16 * ω + 8 * ω * L, ?_⟩
  filter_upwards [hlim.eventually (eventually_le_nhds (half_pos hr)),
    hlim.eventually (eventually_lt_nhds (half_pos hρ))] with k hk1 hk2
  set n : ℕ := 2 ^ (k + 2) with hn
  have hP : PolySetupθ θ ω (uniformAngles ω n) := polySetup_dyadic hs k
  have hK := hKs k
  set η := Metric.hausdorffDist (Ks k) Kstar with hη
  have hη0 : 0 ≤ η := Metric.hausdorffDist_nonneg
  have hKkc := hK.1.1.isCompact
  have hKkne := hK.1.1.nonempty
  have hballK : Metric.closedBall z (r / 2) ⊆ Ks k :=
    closedBall_subset_of_hausdorffDist hKc hKne hKkc hK.1.1.convex hKkne hr.le hball hk1
  have hRK : Ks k ⊆ Metric.closedBall 0 R := hK.2.1.trans hRB
  have hmargin : ∀ y ∈ Ks k, Metric.closedBall y (ρ / 4) ⊆ B := by
    intro y hy x hx
    apply interior_subset
    apply hthick
    rw [Metric.mem_thickening_iff_infDist_lt hKne]
    have h1 : Metric.infDist y Kstar ≤ η := Metric.infDist_le_hausdorffDist_of_mem hy
      (hausdorffEDist_ne_top_of_isCompact hKkc hKc hKkne hKne)
    have h2 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Kstar)
    have h3 := Metric.mem_closedBall.1 hx
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_two_pow
  have hδn : ω / n ≤ ω := div_le_self hω.le hn1
  have hA : 0 ≤ 4 * (ω / n) * η := by positivity
  have hB : 0 ≤ 4 * ω * L * η := by positivity
  have hbound : ∀ φ ∈ diamondθFin θ ω (uniformAngles ω n),
      max (defectθ θ ω (uniformAngles ω n) (Ks k) φ) 0 ≤
        4 * (ω / n) * η + (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0) := by
    intro φ hφ
    by_cases hF : φ ∈ fanθFin θ ω
    · rw [if_pos hF]
      refine max_le ?_ (by linarith)
      by_cases hσ : 0 < sigmaHθ θ ω (uniformAngles ω n) (supportFn (Ks k)) φ
      · have := defectθ_le_pinned hP hKc hKne hK hR0 (half_pos hr) (by positivity : 0 < ρ / 4)
          hballK hRK hmargin hF hσ
        linarith
      · have hτ := tauH_nonnegθ hP hK.1 hφ
        rw [defectθ, edgeLength_eq_sigmaHθ hP hK.1 hφ, tauθ_eq_tauHθ hP hK.1 hφ]
        linarith [not_lt.1 hσ]
    · rw [if_neg hF, add_zero]
      exact max_le (defectθ_le_floating hP hKc hKne hK hR0 (half_pos hr)
        (by positivity : 0 < ρ / 4) hballK hRK hmargin hφ hF) hA
  have hcardD := card_diamondθFin_le θ ω (uniformAngles ω n)
  have hfan := sum_ite_fan_le θ ω (uniformAngles ω n) hB
  have hcard := div_mul_card_le hω.le n
  unfold totalDefectθ
  calc ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n), max (defectθ θ ω (uniformAngles ω n) (Ks k) φ) 0
      ≤ ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n),
          (4 * (ω / n) * η + (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0)) :=
        Finset.sum_le_sum hbound
    _ = (diamondθFin θ ω (uniformAngles ω n)).card * (4 * (ω / n) * η) +
          ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n),
            (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (uniformAngles ω n).card + 2) * (4 * (ω / n) * η) + 2 * (4 * ω * L * η) :=
        add_le_add (mul_le_mul_of_nonneg_right hcardD hA) hfan
    _ = 8 * (ω / n * (uniformAngles ω n).card) * η + 8 * (ω / n) * η + 8 * ω * L * η := by ring
    _ ≤ 8 * ω * η + 8 * ω * η + 8 * ω * L * η := by
        have h1 := mul_le_mul_of_nonneg_right hcard hη0
        have h2 := mul_le_mul_of_nonneg_right hδn hη0
        linarith
    _ = (16 * ω + 8 * ω * L) * η := by ring

/-- **Theorem 12.3.1**, the defect input: every maximizing ω-cap is a defect limit
(Lemma 12.2.3 and Proposition 12.2.4). -/
theorem thm1231Defect : Thm1231Defect := thm1231Defect_of lemma1223 prop1224

end AngledSofa.Acute
