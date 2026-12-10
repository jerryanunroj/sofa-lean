import SofaProof.Obtuse.PatternI.C2063Defs

/-!
# Theorem 20.6.3: which side survives at marginal points

The paragraph "Which side survives?" of the proof of Theorem 20.6.3: "Take a marginal point as
in Lemma 20.6.2. All active parameters are interior since `p₂ > 0`. Fix a direction `v` with
`n · v > 0`. If `p + εv ∈ W(u_ε)` along a sequence `ε ↓ 0`, take a subsequence with `u_ε → u`.
Then `u` is active and `p = q(u)`. At `u` the two functions `A_p`, `B_p` vanish with nonzero
derivatives of opposite signs. Thus near `u`, `max(A_p(t), B_p(t)) ≥ c₀|t − u|` for some
`c₀ > 0`. Membership in the wedge gives `|u_ε − u| = O(ε)`. By tangency
`n · (q(u_ε) − p) = o(ε)`. But `n` remains a positive combination of the two wall normals at
`u_ε`, so the wedge lies strictly below its apex in direction `n`. This contradicts `n · v > 0`.

If `n · v < 0`, fix any active `u`. The line `v − λq'(u)` meets the open cone `W(u) − q(u)`,
since the line is parallel to `n⊥` and the cone contains vectors at every strictly negative
`n`-level. Choose such a `λ`. Differentiability of `q` and continuity of the wall normals give
`p + εv ∈ W(u + λε)` for all sufficiently small `ε > 0`."

The subsequence argument is replaced by a compactness argument over the parameter interval
`[0, θ]` (`IsCompact.eventually_forall_of_forall_eventually`): near an inactive parameter the
point stays out of the wedges by continuity, and near an active one by the estimate above
(`S2063.active_out`). The existence of an active parameter for a point of `cl N`
(`S2063.exists_active`) is the same compactness argument.

## Main statements

* `S2063.active_out`, `S2063.active_in`: the two local arguments at an active parameter.
* `side2063_of : Lem2062 → Side2063`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

namespace S2063

variable {θ : ℝ} {K : Set ℝ²}

theorem mem_wedgeS_iff {z : ℝ²} {t : ℝ} :
    z ∈ wedgeS θ K t ↔ Aval θ K z t < 0 ∧ Bval K z t < 0 := by
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, Aval, Bval]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem aval_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (z : ℝ²) (t : ℝ) :
    Aval θ K z t = ⟪z - innerC θ K t, u (al θ t)⟫ := by
  rw [Aval, inner_sub_left, inner_innerC_u_al hs hc]

theorem bval_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (z : ℝ²) (t : ℝ) :
    Bval K z t = ⟪z - innerC θ K t, u (be t)⟫ := by
  rw [Bval, inner_sub_left, inner_innerC_u_be hs hc]

theorem continuous_al' (θ : ℝ) : Continuous (al θ) := by
  unfold al; fun_prop

theorem continuous_be' : Continuous be := by
  unfold be; fun_prop

theorem continuous_aval (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous fun x : ℝ² × ℝ => Aval θ K x.1 x.2 := by
  unfold Aval
  have h1 := continuous_supportFn hK hne
  have h2 := continuous_al' θ
  exact (continuous_fst.inner (continuous_u.comp (h2.comp continuous_snd))).sub
    ((h1.comp (h2.comp continuous_snd)).sub continuous_const)

theorem continuous_bval (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous fun x : ℝ² × ℝ => Bval K x.1 x.2 := by
  unfold Bval
  have h1 := continuous_supportFn hK hne
  have h2 := continuous_be'
  exact (continuous_fst.inner (continuous_u.comp (h2.comp continuous_snd))).sub
    ((h1.comp (h2.comp continuous_snd)).sub continuous_const)

/-- `cl W(t) ⊇ {A ≤ 0, B ≤ 0}`. -/
theorem mem_closure_wedge (hc : 0 < 1 + cos θ) {p : ℝ²} {t : ℝ} (ha : Aval θ K p t ≤ 0)
    (hb : Bval K p t ≤ 0) : p ∈ closure (wedgeS θ K t) := by
  set w : ℝ² := u (al θ t) + u (be t)
  have hlim : Tendsto (fun δ : ℝ => p + δ • (-w)) (𝓝[>] (0 : ℝ)) (𝓝 p) := T2063.tendsto_ray p (-w)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [mem_wedgeS_iff]
  have hwa : ⟪w, u (al θ t)⟫ = 1 + cos θ := by
    simp only [w, inner_add_left, inner_u_u, inner_u_be_u_al]
  have hwb : ⟪w, u (be t)⟫ = 1 + cos θ := by
    simp only [w, inner_add_left, inner_u_u, inner_u_al_u_be]; ring
  have e1 : Aval θ K (p + δ • -w) t = Aval θ K p t - δ * (1 + cos θ) := by
    simp only [Aval, inner_add_left, real_inner_smul_left, inner_neg_left, hwa]; ring
  have e2 : Bval K (p + δ • -w) t = Bval K p t - δ * (1 + cos θ) := by
    simp only [Bval, inner_add_left, real_inner_smul_left, inner_neg_left, hwb]; ring
  rw [e1, e2]
  have := mul_pos hδ hc
  constructor <;> linarith

/-- Near an inactive parameter the points near `p` stay out of the wedges. -/
theorem eventually_not_mem_wedge (hK : IsCompact K) (hne : K.Nonempty) {p : ℝ²} {t₀ : ℝ}
    (h : 0 < Aval θ K p t₀ ∨ 0 < Bval K p t₀) :
    ∀ᶠ x : ℝ² × ℝ in 𝓝 (p, t₀), x.1 ∉ wedgeS θ K x.2 := by
  rcases h with h | h
  · filter_upwards [((continuous_aval hK hne).tendsto (p, t₀)).eventually (lt_mem_nhds h)]
      with x hx hw
    exact absurd (mem_wedgeS_iff.1 hw).1 (not_lt.2 hx.le)
  · filter_upwards [((continuous_bval hK hne).tendsto (p, t₀)).eventually (lt_mem_nhds h)]
      with x hx hw
    exact absurd (mem_wedgeS_iff.1 hw).2 (not_lt.2 hx.le)

/-- **An active parameter** (Lemma 20.4.1): a point of `cl N` lies in `cl W(w)` for some
`w ∈ [0, θ]`, in the form `A_p(w) ≤ 0`, `B_p(w) ≤ 0`. -/
theorem exists_active (hK : IsCompact K) (hne : K.Nonempty) {p : ℝ²}
    (hp : p ∈ closure (nicheI θ K)) :
    ∃ w ∈ Icc 0 θ, Aval θ K p w ≤ 0 ∧ Bval K p w ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ t₀ ∈ Icc 0 θ, ∀ᶠ x : ℝ² × ℝ in 𝓝 (p, t₀), x.1 ∉ wedgeS θ K x.2 := by
    intro t₀ ht
    refine eventually_not_mem_wedge hK hne ?_
    by_cases ha : Aval θ K p t₀ ≤ 0
    · exact Or.inr (hcon t₀ ht ha)
    · exact Or.inl (not_le.1 ha)
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun z t => z ∉ wedgeS θ K t) key
  rw [mem_closure_iff_nhds] at hp
  obtain ⟨z, hz, hzN⟩ := hp _ hev
  obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 hzN
  exact hz t ht hw

/-- **The outer side at an active parameter** (proof of Theorem 20.6.3): if `p = q(t₀)` with
`q'(t₀) = G v_α + F v_β`, `F, G > 0`, `n · q'(t₀) = 0`, `n = x u_α(t₀) + y u_β(t₀)` with
`x, y > 0`, and `n · v > 0`, then `p + εv ∉ W(t)` for all `ε > 0` and all `t` near `t₀`. -/
theorem active_out (hs : sin θ ≠ 0) (hsp : 0 < sin θ) (hc : 1 + cos θ ≠ 0) {p e : ℝ²}
    {t₀ ν F G x y : ℝ} (hp : p = innerC θ K t₀)
    (hd : HasDerivAt (innerC θ K) (G • v (al θ t₀) + F • v (be t₀)) t₀)
    (hn : ⟪G • v (al θ t₀) + F • v (be t₀), u ν⟫ = 0) (hF : 0 < F) (hG : 0 < G) (hx : 0 < x)
    (hy : 0 < y) (hu : u ν = x • u (al θ t₀) + y • u (be t₀)) (hv : 0 < ⟪e, u ν⟫) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), t₀), 0 < z.1 → p + z.1 • e ∉ wedgeS θ K z.2 := by
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ², q' = G • v (al θ t₀) + F • v (be t₀) := ⟨_, rfl⟩
  rw [← hq'] at hd hn
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ², n = u ν := ⟨_, rfl⟩
  rw [← hn_def] at hu hv hn
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⟪e, n⟫ := ⟨_, rfl⟩
  rw [← hm] at hv
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = min F G * sin θ / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have : 0 < min F G := lt_min hF hG
    have := mul_pos this hsp
    rw [hc_def]; linarith
  have hcF : c < F * sin θ := by
    have : min F G ≤ F := min_le_left _ _
    have : min F G * sin θ ≤ F * sin θ := mul_le_mul_of_nonneg_right this hsp.le
    have : 0 < F * sin θ := mul_pos hF hsp
    rw [hc_def]; linarith
  have hcG : c < G * sin θ := by
    have : min F G ≤ G := min_le_right _ _
    have : min F G * sin θ ≤ G * sin θ := mul_le_mul_of_nonneg_right this hsp.le
    have : 0 < G * sin θ := mul_pos hG hsp
    rw [hc_def]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * ‖e‖ / c := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (c / 2) (m / (4 * (M + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hηc : η ≤ c / 2 := by rw [hη]; exact min_le_left _ _
  have hηM : η * M ≤ m / 4 := by
    have h1 : η ≤ m / (4 * (M + 1)) := by rw [hη]; exact min_le_right _ _
    calc η * M ≤ m / (4 * (M + 1)) * M := mul_le_mul_of_nonneg_right h1 hM0
      _ ≤ m / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖e‖ + M * (‖q'‖ + c) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = m / (4 * (L + 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hLκ : L * κ ≤ m / 4 := by
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the facts near `t₀`
  have E1 : ∀ᶠ t in 𝓝 t₀, ‖innerC θ K t - innerC θ K t₀ - (t - t₀) • q'‖ ≤ η * |t - t₀| := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def hη0
    filter_upwards [this] with t ht
    rwa [Real.norm_eq_abs] at ht
  have hAl : Continuous fun t => ⟪q', u (al θ t)⟫ :=
    continuous_const.inner (continuous_u.comp (continuous_al' θ))
  have hBe : Continuous fun t => ⟪q', u (be t)⟫ :=
    continuous_const.inner (continuous_u.comp continuous_be')
  have vA : ⟪q', u (al θ t₀)⟫ = -(F * sin θ) := by
    simp only [hq', inner_add_left, real_inner_smul_left, inner_v_u, inner_v_be_u_al]; ring
  have vB : ⟪q', u (be t₀)⟫ = G * sin θ := by
    simp only [hq', inner_add_left, real_inner_smul_left, inner_v_u, inner_v_al_u_be]; ring
  have E2 : ∀ᶠ t in 𝓝 t₀, ⟪q', u (al θ t)⟫ < -c :=
    (hAl.tendsto t₀).eventually (gt_mem_nhds (by rw [vA]; linarith))
  have E3 : ∀ᶠ t in 𝓝 t₀, c < ⟪q', u (be t)⟫ :=
    (hBe.tendsto t₀).eventually (lt_mem_nhds (by rw [vB]; linarith))
  have hNt : Continuous fun t => x • u (al θ t) + y • u (be t) :=
    ((continuous_u.comp (continuous_al' θ)).const_smul x).add
      ((continuous_u.comp continuous_be').const_smul y)
  have E4 : ∀ᶠ t in 𝓝 t₀, ‖x • u (al θ t) + y • u (be t) - n‖ < κ := by
    have := Metric.tendsto_nhds.1 (hNt.tendsto t₀) κ hκ0
    filter_upwards [this] with t ht
    rwa [dist_eq_norm, ← hu] at ht
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ ε : ℝ, 0 < ε → p + ε • e ∉ wedgeS θ K t := by
    filter_upwards [E1, E2, E3, E4] with t h1 h2 h3 h4 ε hε hw
    rw [mem_wedgeS_iff, aval_eq hs hc, bval_eq hs hc] at hw
    obtain ⟨hA, hB⟩ := hw
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = t - t₀ := ⟨_, rfl⟩
    rw [← hτ] at h1
    obtain ⟨r, hr⟩ : ∃ r : ℝ², r = innerC θ K t - innerC θ K t₀ - τ • q' := ⟨_, rfl⟩
    rw [← hr] at h1
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ², Z = p + ε • e - innerC θ K t := ⟨_, rfl⟩
    rw [← hZ] at hA hB
    have eZ : Z = ε • e - τ • q' - r := by
      rw [hZ, hr, hp]; abel
    have hnorm1 : ∀ w : ℝ², ∀ φ : ℝ, |⟪w, u φ⟫| ≤ ‖w‖ := fun w φ => by
      have := abs_real_inner_le_norm w (u φ); rwa [norm_u, mul_one] at this
    -- `A = ε ⟪v, u_α⟫ − τ ⟪q', u_α⟫ − ⟪r, u_α⟫`
    have eA : ⟪Z, u (al θ t)⟫ = ε * ⟪e, u (al θ t)⟫ - τ * ⟪q', u (al θ t)⟫ - ⟪r, u (al θ t)⟫ := by
      rw [eZ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have eB : ⟪Z, u (be t)⟫ = ε * ⟪e, u (be t)⟫ - τ * ⟪q', u (be t)⟫ - ⟪r, u (be t)⟫ := by
      rw [eZ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hrA := abs_le.1 ((hnorm1 r (al θ t)).trans h1)
    have hrB := abs_le.1 ((hnorm1 r (be t)).trans h1)
    have hvA := abs_le.1 (hnorm1 e (al θ t))
    have hvB := abs_le.1 (hnorm1 e (be t))
    have hεv : 0 ≤ ε * ‖e‖ := by positivity
    -- `|τ| c ≤ 2 ε ‖v‖`
    have hτc : |τ| * c ≤ 2 * (ε * ‖e‖) := by
      rcases le_total 0 τ with h0 | h0
      · rw [abs_of_nonneg h0] at hrA ⊢
        have k1 : τ * ⟪q', u (al θ t)⟫ ≤ τ * (-c) := mul_le_mul_of_nonneg_left h2.le h0
        have k2 : ε * (-‖e‖) ≤ ε * ⟪e, u (al θ t)⟫ := mul_le_mul_of_nonneg_left hvA.1 hε.le
        have k3 : η * τ ≤ c / 2 * τ := mul_le_mul_of_nonneg_right hηc h0
        rw [eA] at hA
        linarith [hrA.2]
      · rw [abs_of_nonpos h0] at hrB ⊢
        have k1 : (-τ) * c ≤ (-τ) * ⟪q', u (be t)⟫ :=
          mul_le_mul_of_nonneg_left h3.le (by linarith)
        have k2 : ε * (-‖e‖) ≤ ε * ⟪e, u (be t)⟫ := mul_le_mul_of_nonneg_left hvB.1 hε.le
        have k3 : η * -τ ≤ c / 2 * -τ := mul_le_mul_of_nonneg_right hηc (by linarith)
        rw [eB] at hB
        linarith [hrB.2]
    have hτM : |τ| ≤ M * ε := by
      rw [hM, div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    -- the combination `x A + y B = ⟪Z, n_t⟫ < 0`
    obtain ⟨nt, hnt⟩ : ∃ nt : ℝ², nt = x • u (al θ t) + y • u (be t) := ⟨_, rfl⟩
    rw [← hnt] at h4
    have hcomb : ⟪Z, nt⟫ < 0 := by
      rw [hnt, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have k1 := mul_neg_of_pos_of_neg hx hA
      have k2 := mul_neg_of_pos_of_neg hy hB
      linarith only [k1, k2]
    have esplit : ⟪Z, nt⟫ = ⟪Z, n⟫ + ⟪Z, nt - n⟫ := by rw [inner_sub_right]; ring
    have eZn : ⟪Z, n⟫ = ε * m - ⟪r, n⟫ := by
      rw [eZ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hn,
        ← hm]
      ring
    have hrn : ⟪r, n⟫ ≤ η * |τ| := by
      rw [hn_def]; exact (le_abs_self _).trans ((hnorm1 r ν).trans h1)
    have hZn : ‖Z‖ ≤ ε * ‖e‖ + |τ| * (‖q'‖ + c) := by
      rw [eZ]
      have h5 : ‖ε • e - τ • q' - r‖ ≤ ‖ε • e‖ + ‖τ • q'‖ + ‖r‖ := by
        have := norm_sub_le (ε • e - τ • q') r
        have := norm_sub_le (ε • e) (τ • q')
        linarith only [this, ‹‖ε • e - τ • q' - r‖ ≤ ‖ε • e - τ • q'‖ + ‖r‖›]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at h5
      have k : η * |τ| ≤ c * |τ| :=
        mul_le_mul_of_nonneg_right (by linarith only [hηc, hc0]) (abs_nonneg _)
      have k2 : |τ| * ‖q'‖ = ‖q'‖ * |τ| := mul_comm _ _
      linarith only [h5, h1, k, k2]
    have hZd : |⟪Z, nt - n⟫| ≤ ‖Z‖ * κ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h4.le (norm_nonneg _))
    have hZκ : ‖Z‖ * κ ≤ ε * (m / 4) := by
      have : ε * ‖e‖ + |τ| * (‖q'‖ + c) ≤ ε * L := by
        have : |τ| * (‖q'‖ + c) ≤ M * ε * (‖q'‖ + c) :=
          mul_le_mul_of_nonneg_right hτM (by positivity)
        rw [hL]; linarith only [this]
      calc ‖Z‖ * κ ≤ ε * L * κ := mul_le_mul_of_nonneg_right (hZn.trans this) hκ0.le
        _ = ε * (L * κ) := by ring
        _ ≤ ε * (m / 4) := mul_le_mul_of_nonneg_left hLκ hε.le
    have hητ : η * |τ| ≤ ε * (m / 4) := by
      calc η * |τ| ≤ η * (M * ε) := mul_le_mul_of_nonneg_left hτM hη0.le
        _ = ε * (η * M) := by ring
        _ ≤ ε * (m / 4) := mul_le_mul_of_nonneg_left hηM hε.le
    have k1 := (abs_le.1 hZd).1
    have k2 : 0 < ε * m := mul_pos hε hv
    linarith only [k1, k2, hητ, hZκ, hrn, esplit, eZn, hcomb]
  have hsnd : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 ((0 : ℝ), t₀)) (𝓝 t₀) :=
    continuous_snd.tendsto _
  filter_upwards [hsnd.eventually hev] with z hz hz0
  exact hz z.1 hz0

/-- **The inner side at an active parameter** (proof of Theorem 20.6.3): if `0 < t₀ < θ`,
`p = q(t₀)`, `q'(t₀) ≠ 0`, `n · q'(t₀) = 0`, `n = x u_α(t₀) + y u_β(t₀)` with `x, y > 0`, and
`n · v < 0`, then `p + εv ∈ W(t₀ + λε) ⊆ N` for all small `ε > 0`. -/
theorem active_in (hs : sin θ ≠ 0) (hc0 : 0 < 1 + cos θ) {p e q' : ℝ²}
    {t₀ ν x y : ℝ} (ht : t₀ ∈ Ioo 0 θ) (hp : p = innerC θ K t₀)
    (hd : HasDerivAt (innerC θ K) q' t₀) (hq0 : q' ≠ 0) (hn : ⟪q', u ν⟫ = 0) (hx : 0 < x)
    (hy : 0 < y) (hu : u ν = x • u (al θ t₀) + y • u (be t₀)) (hv : ⟪e, u ν⟫ < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • e ∈ nicheI θ K := by
  have hc : 1 + cos θ ≠ 0 := hc0.ne'
  set w₀ : ℝ² := -(u (al θ t₀) + u (be t₀)) with hw₀
  have hw₀a : ⟪w₀, u (al θ t₀)⟫ = -(1 + cos θ) := by
    simp only [hw₀, inner_neg_left, inner_add_left, inner_u_u, inner_u_be_u_al]
  have hw₀b : ⟪w₀, u (be t₀)⟫ = -(1 + cos θ) := by
    simp only [hw₀, inner_neg_left, inner_add_left, inner_u_u, inner_u_al_u_be]; ring
  have hw₀n : ⟪w₀, u ν⟫ = -((x + y) * (1 + cos θ)) := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, hw₀a, hw₀b]; ring
  have hw₀n' : ⟪w₀, u ν⟫ < 0 := by rw [hw₀n]; have := add_pos hx hy; nlinarith
  set k : ℝ := ⟪e, u ν⟫ / ⟪w₀, u ν⟫ with hk
  have hk0 : 0 < k := div_pos_of_neg_of_neg hv hw₀n'
  set w : ℝ² := k • w₀ with hw
  have hwn : ⟪w, u ν⟫ = ⟪e, u ν⟫ := by
    rw [hw, real_inner_smul_left, hk, div_mul_cancel₀ _ hw₀n'.ne]
  have hwa : ⟪w, u (al θ t₀)⟫ < 0 := by
    rw [hw, real_inner_smul_left, hw₀a]; nlinarith
  have hwb : ⟪w, u (be t₀)⟫ < 0 := by
    rw [hw, real_inner_smul_left, hw₀b]; nlinarith
  -- `v − w = λ q'`
  have hq'v : ⟪q', v ν⟫ ≠ 0 := by
    intro h0
    apply hq0
    rw [decomp_u_v ν q', hn, h0, zero_smul, zero_smul, add_zero]
  set lam : ℝ := ⟪e - w, v ν⟫ / ⟪q', v ν⟫ with hlam
  have hvw : e - w = lam • q' := by
    have h1 : ⟪e - w, u ν⟫ = 0 := by rw [inner_sub_left, hwn, sub_self]
    rw [decomp_u_v ν (e - w), h1, zero_smul, zero_add, decomp_u_v ν q', hn, zero_smul, zero_add,
      smul_smul, hlam, div_mul_cancel₀ _ hq'v]
  -- the slope of `g(ε) = p + εv − q(t₀ + λε)` at `0` is `w`
  set g : ℝ → ℝ² := fun ε => p + ε • e - innerC θ K (t₀ + lam * ε) with hg
  have hlin : HasDerivAt (fun ε : ℝ => t₀ + lam * ε) lam 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).const_add t₀
  have hd' : HasDerivAt (innerC θ K) q' (t₀ + lam * 0) := by rwa [mul_zero, add_zero]
  have hcomp : HasDerivAt ((innerC θ K) ∘ fun ε : ℝ => t₀ + lam * ε) (lam • q') 0 :=
    HasDerivAt.scomp (0 : ℝ) hd' hlin
  have hgd : HasDerivAt g (e - lam • q') 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => p + ε • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    exact h1.sub hcomp
  have hg0 : g 0 = 0 := by simp [hg, hp]
  have hslope : Tendsto (fun ε : ℝ => ε⁻¹ • g ε) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    have := hgd.tendsto_slope_zero_right
    rw [← hvw, sub_sub_cancel] at this
    simpa [hg0] using this
  have hlinT : Tendsto (fun ε : ℝ => t₀ + lam * ε) (𝓝[>] (0 : ℝ)) (𝓝 t₀) := by
    have := hlin.continuousAt.tendsto
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hA : Tendsto (fun ε : ℝ => ⟪ε⁻¹ • g ε, u (al θ (t₀ + lam * ε))⟫) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪w, u (al θ t₀)⟫) :=
    hslope.inner (((continuous_u.comp (continuous_al' θ)).tendsto t₀).comp hlinT)
  have hB : Tendsto (fun ε : ℝ => ⟪ε⁻¹ • g ε, u (be (t₀ + lam * ε))⟫) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪w, u (be t₀)⟫) :=
    hslope.inner (((continuous_u.comp continuous_be').tendsto t₀).comp hlinT)
  filter_upwards [hA.eventually (gt_mem_nhds hwa), hB.eventually (gt_mem_nhds hwb),
    hlinT.eventually (isOpen_Ioo.mem_nhds ht), self_mem_nhdsWithin] with ε h1 h2 h3 (hε : 0 < ε)
  refine mem_iUnion₂.2 ⟨t₀ + lam * ε, Ioo_subset_Icc_self h3, ?_⟩
  rw [mem_wedgeS_iff, aval_eq hs hc, bval_eq hs hc]
  rw [real_inner_smul_left] at h1 h2
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  constructor
  · by_contra hh; push Not at hh
    exact absurd h1 (not_lt.2 (mul_nonneg hεi.le hh))
  · by_contra hh; push Not at hh
    exact absurd h2 (not_lt.2 (mul_nonneg hεi.le hh))

end S2063

open S2063 in
/-- **Which side survives at marginal points** (proof of Theorem 20.6.3), from Lemma 20.6.2. -/
theorem side2063_of (hL : Lem2062) : Side2063 := by
  intro θ h0 h1 K hK hg hlen
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hs : sin θ ≠ 0 := hsp.ne'
  have hc0 : 0 < 1 + cos θ := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hπ
    linarith
  have hc : 1 + cos θ ≠ 0 := hc0.ne'
  have hKc := hK.isCompact
  have hne := hK.nonempty
  filter_upwards [hL θ h0 h1 K hK hg hlen, ae_restrict_mem (T2063.measurableSet_Zset θ K)]
    with p hp hpZ
  obtain ⟨ν, hνe, hact⟩ := hp
  refine ⟨ν, (hνe ν).2 ⟨0, by simp⟩, fun e => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · -- the outer side survives
    have key : ∀ t₀ ∈ Icc 0 θ, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), t₀),
        0 < z.1 → p + z.1 • e ∉ wedgeS θ K z.2 := by
      intro t₀ ht
      by_cases ha : Aval θ K p t₀ ≤ 0 ∧ Bval K p t₀ ≤ 0
      · obtain ⟨hpq, F, G, hd, -, hn, hF, hG, x, y, hx, hy, hu⟩ :=
          hact t₀ ht (mem_closure_wedge hc0 ha.1 ha.2)
        exact active_out hs hsp hc hpq hd hn hF hG hx hy hu hv
      · have h' : 0 < Aval θ K p t₀ ∨ 0 < Bval K p t₀ := by
          by_contra hh; push Not at hh; exact ha hh
        have hcont : Continuous fun z : ℝ × ℝ => (p + z.1 • e, z.2) := by fun_prop
        have ht' := hcont.tendsto ((0 : ℝ), t₀)
        simp only [zero_smul, add_zero] at ht'
        filter_upwards [ht'.eventually (eventually_not_mem_wedge hKc hne h')] with z hz _
        exact hz
    have hev := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (ε : ℝ) t => 0 < ε → p + ε • e ∉ wedgeS θ K t) key
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) hN
    obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 hN
    exact hε t ht hε0 hw
  · -- the inner side lies in the niche
    obtain ⟨⟨-, hp1⟩, hpc, -⟩ := hpZ
    obtain ⟨w, hw, ha, hb⟩ := exists_active hKc hne hpc
    have hw0 : w ≠ 0 := by
      rintro rfl
      have e : be 0 = π / 2 := by simp [be]
      simp only [Bval, e, inner_u_pi_div_two, hK.supp_top, sub_self, sub_zero] at hb
      exact absurd hp1 (not_lt.2 hb)
    have hwθ : w ≠ θ := by
      intro hwt
      rw [hwt] at ha
      have e : al θ θ = π / 2 := by simp only [al]; ring
      simp only [Aval, e, inner_u_pi_div_two, hK.supp_top, sub_self, sub_zero] at ha
      exact absurd hp1 (not_lt.2 ha)
    have hwI : w ∈ Ioo 0 θ := ⟨lt_of_le_of_ne hw.1 (Ne.symm hw0), lt_of_le_of_ne hw.2 hwθ⟩
    obtain ⟨hpq, F, G, hd, hq0, hn, -, -, x, y, hx, hy, hu⟩ :=
      hact w hw (mem_closure_wedge hc0 ha hb)
    exact active_in hs hc0 hwI hpq hd hq0 hn hx hy hu hv

end AngledSofa.Obtuse.PatternI.C2076
