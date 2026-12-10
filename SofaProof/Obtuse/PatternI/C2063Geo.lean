import SofaProof.Obtuse.PatternI.C2063Defs

/-!
# Theorem 20.6.3: the geometry of the layers

The layer limits in the proof of Theorem 20.6.3 ("The speed of the boundary") compare the moved
body `K(d)` with `K` along the rays from a fixed `o ∈ int K`: "Fix `o ∈ int K`. Every boundary
point has the form `p = o + r e`. [...] The point `p + s e` lies in `K(d)` exactly when
`s ≤ (d − 1)/(e · n) + o(d − 1)` for every outer normal `n` of `p`". Here are the elementary
facts behind this.

## Main statements

* `G2063.core`: the compactness estimate behind the `o(d − 1)` term: if `g ≥ 0` and `k` are
  continuous on a compact `C` and `k < a` wherever `g = 0`, then `σ k ≤ g + σ a` on `C` for all
  small `σ ≥ 0`.
* `G2063.seg_mem_interior`, `G2063.beyond_not_mem`, `G2063.ray_inj`, `G2063.ray_exit`: rays
  from an interior point meet the boundary exactly once.
* `G2063.shrink_mem_Kd`, `G2063.K_subset_Kd`: `o + (1 − (1 − d)/r)(K − o) ⊆ K(d)` for `d ≤ 1`,
  if `B(o, r) ⊆ K`; `K ⊆ K(d)` for `d ≥ 1`.
* `G2063.out_mem`: the outer layer at a boundary point whose normals in `J` have speed below
  `a`.
* `G2063.dom`, `G2063.in_mem`: the inner layer has width at most `(1 − d)/r`, and at most
  `(1 − d)/b` at a boundary point whose normals in `J` have speed above `b`.
* `G2063.floor_edge`, `G2063.u_ne_of_mem_J`: floor points have the normal `−e₂`, which is not
  in `J`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace G2063

/-- **The compactness estimate**: if `g ≥ 0` and `k` are continuous on a compact `C`, and
`k < a` wherever `g = 0`, then `σ k ≤ g + σ a` on `C` for all small `σ ≥ 0`. -/
theorem core {C : Set ℝ} (hC : IsCompact C) {g k : ℝ → ℝ} (hg : ContinuousOn g C)
    (hk : ContinuousOn k C) (hg0 : ∀ ψ ∈ C, 0 ≤ g ψ) {a : ℝ}
    (h : ∀ ψ ∈ C, g ψ = 0 → k ψ < a) :
    ∃ σ₀ > 0, ∀ σ, 0 ≤ σ → σ ≤ σ₀ → ∀ ψ ∈ C, σ * k ψ ≤ g ψ + σ * a := by
  set C' := C ∩ k ⁻¹' Ici a with hC'
  have hC'c : IsCompact C' :=
    hC.of_isClosed_subset (hk.preimage_isClosed_of_isClosed hC.isClosed isClosed_Ici)
      inter_subset_left
  by_cases hne : C'.Nonempty
  · obtain ⟨ψ₀, hψ₀, hmin⟩ := hC'c.exists_isMinOn hne (hg.mono inter_subset_left)
    obtain ⟨ψ₁, hψ₁, hmax⟩ := hC'c.exists_isMaxOn hne (hk.mono inter_subset_left)
    have hm : 0 < g ψ₀ := by
      rcases (hg0 ψ₀ hψ₀.1).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (h ψ₀ hψ₀.1 h'.symm) (not_lt.2 hψ₀.2)
    set B := |k ψ₁| + |a| + 1 with hBdef
    have hB : 0 < B := by positivity
    refine ⟨g ψ₀ / B, div_pos hm hB, fun σ hσ hσ₀ ψ hψ => ?_⟩
    by_cases hka : a ≤ k ψ
    · have hψ' : ψ ∈ C' := ⟨hψ, hka⟩
      have h1 : g ψ₀ ≤ g ψ := hmin hψ'
      have h2 : k ψ ≤ k ψ₁ := hmax hψ'
      have h3 : k ψ - a ≤ B := by
        have := le_abs_self (k ψ₁); have := neg_abs_le a; linarith
      have h4 : σ * (k ψ - a) ≤ σ * B := mul_le_mul_of_nonneg_left h3 hσ
      have h5 : σ * B ≤ g ψ₀ := by rwa [le_div_iff₀ hB] at hσ₀
      rw [mul_sub] at h4
      linarith
    · have := mul_le_mul_of_nonneg_left (not_le.1 hka).le hσ
      linarith [hg0 ψ hψ]
  · refine ⟨1, one_pos, fun σ hσ _ ψ hψ => ?_⟩
    have hka : k ψ < a := by
      by_contra hc; exact hne ⟨ψ, hψ, not_lt.1 hc⟩
    have := mul_le_mul_of_nonneg_left hka.le hσ
    linarith [hg0 ψ hψ]

variable {θ : ℝ} {K : Set ℝ²}

theorem seg_mem (hcv : Convex ℝ K) {o p : ℝ²} (ho : o ∈ K) (hp : p ∈ K) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : o + t • (p - o) ∈ K := by
  have := hcv ho hp (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  convert this using 1
  simp only [smul_sub, sub_smul, one_smul]; abel

/-- The half-open segment from an interior point to a point of `K` lies in the interior. -/
theorem seg_mem_interior (hcv : Convex ℝ K) {o p : ℝ²} (ho : o ∈ interior K) (hp : p ∈ K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : o + t • (p - o) ∈ interior K := by
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, add_zero]; exact ho
  apply hcv.openSegment_interior_closure_subset_interior ho (subset_closure hp)
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  simp only [smul_sub, sub_smul, one_smul]; abel

/-- Beyond a boundary point, the ray from an interior point leaves `K`. -/
theorem beyond_not_mem (hcv : Convex ℝ K) {o p : ℝ²} (ho : o ∈ interior K) (hp : p ∈ frontier K)
    {s : ℝ} (hs : 0 < s) : p + s • (p - o) ∉ K := by
  intro hq
  apply hp.2
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have := seg_mem_interior hcv ho hq (t := 1 / (1 + s)) (by positivity)
    (by rw [div_lt_one h1]; linarith)
  convert this using 1
  have e : p + s • (p - o) - o = (1 + s) • (p - o) := by
    simp only [add_smul, one_smul]; abel
  rw [e, smul_smul, one_div_mul_cancel h1.ne', one_smul]; abel

/-- An edge point is a boundary point. -/
theorem edge_frontier (hK : IsCompact K) {p : ℝ²} {ν : ℝ} (hp : p ∈ edge K ν) :
    p ∈ frontier K := by
  refine ⟨subset_closure hp.1, fun hi => ?_⟩
  have := T2063.inner_lt_of_mem_interior hK hi hp
  exact lt_irrefl _ this

/-- A ray from an interior point meets the boundary at most once. -/
theorem ray_inj (hcv : Convex ℝ K) (hKc : IsClosed K) {o p p' : ℝ²} (ho : o ∈ interior K)
    (hp : p ∈ frontier K) (hp' : p' ∈ frontier K) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : o + a • (p - o) = o + a' • (p' - o)) : a = a' ∧ p = p' := by
  have h' : a • (p - o) = a' • (p' - o) := add_left_cancel h
  have key : ∀ {a a' : ℝ} {p p' : ℝ²}, 0 < a' → p ∈ frontier K → p' ∈ frontier K →
      a • (p - o) = a' • (p' - o) → 0 ≤ a → ¬ a < a' := by
    intro a a' p p' ha' hp hp' h ha hlt
    apply hp'.2
    have hpK : p ∈ K := hKc.frontier_subset hp
    have := seg_mem_interior hcv ho hpK (t := a / a') (by positivity) (by rwa [div_lt_one ha'])
    convert this using 1
    rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]; abel
  have hle : a = a' :=
    le_antisymm (not_lt.1 (key ha hp' hp h'.symm ha'.le)) (not_lt.1 (key ha' hp hp' h' ha.le))
  subst hle
  refine ⟨rfl, ?_⟩
  have := smul_right_injective ℝ² ha.ne' h'
  exact sub_left_inj.1 this

/-- Every point of `K` other than `o ∈ int K` lies on the segment from `o` to a boundary
point. -/
theorem ray_exit (hKc : IsCompact K) (hcv : Convex ℝ K) {o z : ℝ²} (ho : o ∈ interior K)
    (hz : z ∈ K) (hzo : z ≠ o) :
    ∃ p ∈ frontier K, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = o + t • (p - o) := by
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall o
  have hn : 0 < ‖z - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hzo)
  set T : Set ℝ := Ici 0 ∩ (fun t : ℝ => o + t • (z - o)) ⁻¹' K with hT
  have hTc : IsClosed T := isClosed_Ici.inter (hKc.isClosed.preimage (by fun_prop))
  have hTb : T ⊆ Icc 0 (R / ‖z - o‖) := by
    rintro t ⟨ht0, htK⟩
    refine ⟨ht0, ?_⟩
    have := hR htK
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] at this
    rwa [le_div_iff₀ hn]
  have hTk : IsCompact T := isCompact_Icc.of_isClosed_subset hTc hTb
  have h1 : (1 : ℝ) ∈ T := ⟨mem_Ici.2 zero_le_one, by simpa using hz⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hTk.exists_isGreatest ⟨1, h1⟩
  have ht1 : 1 ≤ t₀ := hmax h1
  set p := o + t₀ • (z - o) with hp
  have hpK : p ∈ K := ht₀.2
  have hpf : p ∈ frontier K := by
    refine ⟨subset_closure hpK, fun hi => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    set δ := ε / (2 * ‖z - o‖)
    have hδ : 0 < δ := by positivity
    have hq : o + (t₀ + δ) • (z - o) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hp, add_smul]
      rw [show o + (t₀ • (z - o) + δ • (z - o)) - (o + t₀ • (z - o)) = δ • (z - o) by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      rw [show δ * ‖z - o‖ = ε / 2 by simp only [δ]; field_simp]
      linarith
    have := hmax ⟨mem_Ici.2 (by linarith), hq⟩
    linarith
  refine ⟨p, hpf, 1 / t₀, by positivity, by rw [div_le_one (by linarith)]; exact ht1, ?_⟩
  rw [hp, add_sub_cancel_left, smul_smul, one_div_mul_cancel (by linarith), one_smul]; abel

/-- Membership in `K(d)`. -/
theorem mem_Kd {d : ℝ} {z : ℝ²} (h0 : 0 ≤ z 1)
    (h : ∀ ψ ∈ Jθ θ, ⟪z, u ψ⟫ ≤ supportFn K ψ + (d - 1)) : z ∈ Kd θ K d :=
  ⟨h0, mem_iInter₂.2 fun ψ hψ => h ψ hψ⟩

/-- `K ⊆ K(d)` for `d ≥ 1`. -/
theorem K_subset_Kd (hK : IsCapI θ K) {d : ℝ} (hd : 1 ≤ d) : K ⊆ Kd θ K d := fun z hz =>
  mem_Kd (hK.subset hz).1 fun ψ _ => by
    have := le_supportFn hK.isCompact hz ψ; linarith

/-- `o + (1 − (1 − d)/r)(K − o) ⊆ K(d)` for `1 − r ≤ d ≤ 1`, if `B(o, r) ⊆ K`. -/
theorem shrink_mem_Kd (hK : IsCapI θ K) {o : ℝ²} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall o r ⊆ K) {d : ℝ} (hd1 : d ≤ 1) (hdr : 1 - d ≤ r) {z : ℝ²}
    (hz : z ∈ K) : o + (1 - (1 - d) / r) • (z - o) ∈ Kd θ K d := by
  have hoK : o ∈ K := hball (Metric.mem_closedBall_self hr.le)
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - d) / r := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg (by linarith) hr.le
  have hm1 : m ≤ 1 := by rw [hm, div_le_one hr]; exact hdr
  have hmr : m * r = 1 - d := by rw [hm]; field_simp
  have hq : o + (1 - m) • (z - o) ∈ K := seg_mem hK.convex hoK hz (by linarith) (by linarith)
  refine mem_Kd (hK.subset hq).1 fun ψ _ => ?_
  have h1 : ⟪o + r • u ψ, u ψ⟫ ≤ supportFn K ψ := by
    refine le_supportFn hK.isCompact (hball ?_) ψ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  rw [inner_add_left, real_inner_smul_left, inner_u_u, mul_one] at h1
  have h2 := le_supportFn hK.isCompact hz ψ
  rw [inner_add_left, real_inner_smul_left, inner_sub_left]
  have e1 : m * (⟪o, u ψ⟫ - (supportFn K ψ - r)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm0 (by linarith)
  have e2 : (1 - m) * (⟪z, u ψ⟫ - supportFn K ψ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- **The outer layer**: at a boundary point `p` above the floor whose outer side survives, and
whose normals in `J` have speed `(p − o) · n < a`, the points `p + s (p − o)` with
`0 < s ≤ (d − 1)/a` lie in `K(d) ∖ K` and off `N`, for `d > 1` close to `1`. -/
theorem out_mem (hK : IsCapI θ K) {o p : ℝ²} (ho : o ∈ interior K) (hp : p ∈ outSide θ K o)
    {a : ℝ} (ha : 0 < a) (hu : ∀ ψ ∈ Jθ θ, p ∈ edge K ψ → ⟪p - o, u ψ⟫ < a) :
    ∃ δ > 0, ∀ d, 1 < d → d < 1 + δ → ∀ s, 0 < s → s ≤ (d - 1) / a →
      p + s • (p - o) ∈ (Kd θ K d \ K) \ nicheI θ K := by
  obtain ⟨hpf, hp1, hev⟩ := hp
  have hpK : p ∈ K := hK.isCompact.isClosed.frontier_subset hpf
  have hoK : o ∈ K := interior_subset ho
  have hsc := continuous_supportFn hK.isCompact hK.nonempty
  obtain ⟨σ₀, hσ₀, hcore⟩ := core (C := Jθ θ) isCompact_Icc
    (g := fun ψ => supportFn K ψ - ⟪p, u ψ⟫) (k := fun ψ => ⟪p - o, u ψ⟫)
    (hsc.sub (continuous_const.inner continuous_u)).continuousOn
    (continuous_const.inner continuous_u).continuousOn
    (fun ψ _ => by have := le_supportFn hK.isCompact hpK ψ; linarith)
    (a := a) (fun ψ hψ hg => hu ψ hψ ⟨hpK, by show ⟪p, u ψ⟫ = _; linarith⟩)
  obtain ⟨s₀, hs₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hs₀' : 0 < s₀ := hs₀
  set m := min σ₀ (min (s₀ / 2) (p 1)) with hmdef
  have hm : 0 < m := lt_min hσ₀ (lt_min (by linarith) hp1)
  refine ⟨a * m, by positivity, fun d hd1 hd2 s hs hsd => ?_⟩
  have hsm : s < m := by
    have : (d - 1) / a < m := by rw [div_lt_iff₀ ha]; linarith
    linarith
  have hsσ : s ≤ σ₀ := (hsm.trans_le (min_le_left _ _)).le
  have hss : s < s₀ := by
    have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_lt' hsm
    linarith
  have hsp : s < p 1 := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨mem_Kd ?_ fun ψ hψ => ?_, beyond_not_mem hK.convex ho hpf hs⟩, hsub ⟨hs, hss⟩⟩
  · have ho1 := (hK.subset hoK).2
    have e : (p + s • (p - o)) 1 = p 1 + s * (p 1 - o 1) := by
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [e]
    have : s * o 1 ≤ s * 1 := mul_le_mul_of_nonneg_left ho1 hs.le
    have : 0 ≤ s * p 1 := mul_nonneg hs.le hp1.le
    nlinarith
  · have h1 := hcore s hs.le hsσ ψ hψ
    have h2 : s * a ≤ d - 1 := by rwa [le_div_iff₀ ha] at hsd
    rw [inner_add_left, real_inner_smul_left]
    linarith

/-- **The width of the inner layer**: if `B(o, r) ⊆ K` and `1 − r ≤ d ≤ 1`, a point
`o + (1 − σ)(p − o)`, `p ∈ K`, `0 ≤ σ ≤ 1`, outside `K(d)` has `σ < (1 − d)/r`. -/
theorem dom (hK : IsCapI θ K) {o : ℝ²} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall o r ⊆ K) {d : ℝ} (hd1 : d ≤ 1) (hdr : 1 - d ≤ r) {p : ℝ²}
    (hp : p ∈ K) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hn : o + (1 - σ) • (p - o) ∉ Kd θ K d) :
    σ < (1 - d) / r := by
  by_contra hc
  have hc' : (1 - d) / r ≤ σ := not_lt.1 hc
  have hoK : o ∈ K := hball (Metric.mem_closedBall_self hr.le)
  set lam := 1 - (1 - d) / r with hlam
  have hl0 : 0 ≤ lam := by
    have : (1 - d) / r ≤ 1 := by rw [div_le_one hr]; exact hdr
    linarith
  rcases hl0.eq_or_lt with hl | hl
  · apply hn
    have hσ : σ = 1 := by linarith
    have := shrink_mem_Kd hK hr hball hd1 hdr hoK
    rw [hσ, sub_self, zero_smul, add_zero]
    rwa [sub_self, smul_zero, add_zero] at this
  · apply hn
    have ht0 : 0 ≤ (1 - σ) / lam := div_nonneg (by linarith) hl.le
    have ht1 : (1 - σ) / lam ≤ 1 := by rw [div_le_one hl]; linarith
    have hz := seg_mem hK.convex hoK hp ht0 ht1
    have := shrink_mem_Kd hK hr hball hd1 hdr hz
    rw [← hlam, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hl.ne'] at this
    exact this

/-- **The inner layer**: at a point `p ∈ K` whose normals in `J` have speed `(p − o) · n > b`,
the points `o + (1 − σ)(p − o)` with `(1 − d)/b ≤ σ ≤ σ₀` lie in `K(d)`. -/
theorem in_mem (hK : IsCapI θ K) {o p : ℝ²} (ho : o ∈ interior K) (hpK : p ∈ K) {b : ℝ}
    (hb : 0 < b) (hu : ∀ ψ ∈ Jθ θ, p ∈ edge K ψ → b < ⟪p - o, u ψ⟫) :
    ∃ σ₀ > 0, ∀ d σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → σ ≤ 1 → (1 - d) / b ≤ σ →
      o + (1 - σ) • (p - o) ∈ Kd θ K d := by
  have hoK : o ∈ K := interior_subset ho
  have hsc := continuous_supportFn hK.isCompact hK.nonempty
  obtain ⟨σ₀, hσ₀, hcore⟩ := core (C := Jθ θ) isCompact_Icc
    (g := fun ψ => supportFn K ψ - ⟪p, u ψ⟫) (k := fun ψ => -⟪p - o, u ψ⟫)
    (hsc.sub (continuous_const.inner continuous_u)).continuousOn
    (continuous_const.inner continuous_u).neg.continuousOn
    (fun ψ _ => by have := le_supportFn hK.isCompact hpK ψ; linarith)
    (a := -b) (fun ψ hψ hg => by
      have := hu ψ hψ ⟨hpK, by show ⟪p, u ψ⟫ = _; linarith⟩
      linarith)
  refine ⟨σ₀, hσ₀, fun d σ hσ0 hσ hσ1 hdσ => ?_⟩
  have hq := seg_mem hK.convex hoK hpK (t := 1 - σ) (by linarith) (by linarith)
  refine mem_Kd (hK.subset hq).1 fun ψ hψ => ?_
  have h1 := hcore σ hσ0 hσ ψ hψ
  have h2 : 1 - d ≤ σ * b := by rwa [div_le_iff₀ hb] at hdσ
  have e : ⟪o + (1 - σ) • (p - o), u ψ⟫ = ⟪p, u ψ⟫ - σ * ⟪p - o, u ψ⟫ := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_left]; ring
  rw [e]
  linarith

/-- A floor point of a cap lies on the edge with normal `−e₂ = u(3π/2)`. -/
theorem floor_edge (hK : IsCapI θ K) {p : ℝ²} (hp : p ∈ K) (hp1 : p 1 = 0) :
    p ∈ edge K (π / 2 + π) := by
  have e : ∀ z : ℝ², ⟪z, u (π / 2 + π)⟫ = -z 1 := fun z => by
    rw [u_add_pi, inner_neg_right, inner_u_pi_div_two]
  have hs : supportFn K (π / 2 + π) = 0 := by
    refine le_antisymm ((supportFn_le_iff hK.isCompact hK.nonempty _ _).2 fun z hz => ?_) ?_
    · rw [e]; linarith [(hK.subset hz).1]
    · have := le_supportFn hK.isCompact hp (π / 2 + π)
      rwa [e, hp1, neg_zero] at this
  refine ⟨hp, ?_⟩
  show ⟪p, u (π / 2 + π)⟫ = supportFn K (π / 2 + π)
  rw [hs, e, hp1, neg_zero]

/-- The normal `−e₂` of the floor is not in `J`. -/
theorem u_ne_of_mem_J (hθ : θ < π) {ψ : ℝ} (hψ : ψ ∈ Jθ θ) : u ψ ≠ u (π / 2 + π) := by
  intro h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [u_coord_one] at h1
  rw [sin_add, sin_pi, cos_pi, cos_pi_div_two, sin_pi_div_two] at h1
  have hc : sin ψ = cos (ψ - π / 2) := (cos_sub_pi_div_two ψ).symm
  have hh := cos_sq ((ψ - π / 2) / 2)
  rw [show 2 * ((ψ - π / 2) / 2) = ψ - π / 2 by ring] at hh
  have hpos : 0 < cos ((ψ - π / 2) / 2) := by
    apply cos_pos_of_mem_Ioo
    obtain ⟨h1, h2⟩ := hψ
    constructor <;> linarith
  have : 0 < cos ((ψ - π / 2) / 2) ^ 2 := by positivity
  linarith

end G2063

end AngledSofa.Obtuse.PatternI.C2076
