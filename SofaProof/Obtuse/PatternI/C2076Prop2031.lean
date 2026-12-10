import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.ThreePhase.ThetaC
import SofaProof.ThreePhase.G3Mono
import Sofa.Hausdorff

/-!
# Proposition 20.3.1 (first-order structure of every maximizer): the reduction

The printed proof takes the penalized maximizers `K_n` of Lemma 12.2.3 in its obtuse version
(`ω = θ`, `A_n(K) = |K ∖ N_n(K)|`, `M = µ*_I`), and continues: "We have `K_n → K*` and
`A_n(K_n) ≥ M`. Raising one floating support by `r` enlarges the polygon, leaving every other
sampled support fixed and changing that support by at most `r`. The polygon tends to `K_n` as
`r ↓ 0`. Hence for large `n`, (12.2) bounds the gain in `A_n` by `δ_n(2η_n r + r²)`. This is
(20.4) with `ε_n = 2η_n → 0`."

We state the obtuse Lemma 12.2.3 as `Lem1223O` and prove the rest (`prop2031_of`).

* `R2031.raise_isPolyCap`: the raised polygon `C⁺_r` is a polygon cap. Its sampled supports other
  than `ψ₀` are unchanged, and the one at `ψ₀` grows by at most `r` (`R2031.supp_raise_ne`,
  `R2031.supp_raise_le`).
* `R2031.eventually_raise_subset`: `C⁺_r ⊆ int B` for small `r` once `K ⊆ int B`. This is "the
  polygon tends to `K_n` as `r ↓ 0`", in the form used.
* `R2031.penalty_raise_le`: the variation bound (12.2), `P_n(C⁺_r) − P_n(K) ≤ δ(2ηr + r²)`, with
  `|h_K − h_{K*}| ≤ η` on the sampled normals.
* `R2031.firstVar_of_penalMax`: (20.4) with `ε = 2 d_H(K_n, K*)`.
* `prop2031_of : Lem1223O → Prop2031`.

Here `η_n = d_H(K_n, K*)` bounds `|h_{K_n} − h_{K*}|`. The sequence is shifted so that every
`K_n` lies in `int B`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **The penalty (12.1)** on the mesh `Θ_n`, `δ = θ/n`:
`P_n(K) = δ ∑_{t ∈ Θ_n} ((h_K(α(t)) − h_{K*}(α(t)))² + (h_K(β(t)) − h_{K*}(β(t)))²)`. -/
def penaltyO (θ : ℝ) (n : ℕ) (Kstar K : Set ℝ²) : ℝ :=
  θ / n * ∑ t ∈ meshO θ n, ((supportFn K (al θ t) - supportFn Kstar (al θ t)) ^ 2 +
    (supportFn K (be t) - supportFn Kstar (be t)) ^ 2)

/-- A **penalized maximizer** (Lemma 12.2.3, obtuse version): a polygon cap `K ⊆ B` on `Θ_n`
maximizing `A_n − P_n` among the polygon caps on `Θ_n` contained in `B`. -/
def IsPenalMaxO (θ : ℝ) (n : ℕ) (Kstar B K : Set ℝ²) : Prop :=
  IsPolyCapO θ n K ∧ K ⊆ B ∧
    ∀ K' : Set ℝ², IsPolyCapO θ n K' → K' ⊆ B →
      (areaN θ n K').toReal - penaltyO θ n Kstar K' ≤ (areaN θ n K).toReal - penaltyO θ n Kstar K

/-- **Lemma 12.2.3** (penalized selection) in its obtuse version (`ω = θ`,
`A_n(K) = |K ∖ N_n(K)|`, `M = µ*_I`; Proposition 20.3.1): for a cap `K*` with `A(K*) = µ*_I` there
is a compact box `B` with `K* ⊆ int B` such that `A_n − P_n` attains its maximum among the
polygon caps in `B` on every dyadic mesh. Every choice of maximizers converges to `K*` and has
`A_n(K_n) ≥ M` ("We have `K_n → K*` and `A_n(K_n) ≥ M`"). -/
def Lem1223O : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ Kstar : Set ℝ², IsCapI θ Kstar → areaI θ Kstar = muI θ →
    ∃ B : Set ℝ², IsCompact B ∧ Kstar ⊆ interior B ∧
      (∀ k : ℕ, ∃ K, IsPenalMaxO θ (2 ^ (k + 2)) Kstar B K) ∧
      ∀ Ks : ℕ → Set ℝ², (∀ k, IsPenalMaxO θ (2 ^ (k + 2)) Kstar B (Ks k)) →
        Tendsto (fun k => Metric.hausdorffDist (Ks k) Kstar) atTop (𝓝 0) ∧
        ∀ k, muI θ ≤ areaN θ (2 ^ (k + 2)) (Ks k)

namespace R2031

variable {θ : ℝ} {n : ℕ} {K : Set ℝ²}

theorem mem_mesh {t : ℝ} (hθ : 0 < θ) (ht : t ∈ meshO θ n) : 0 < t ∧ t < θ := by
  simp only [meshO, uniformAngles, Finset.mem_image, Finset.mem_Ioo] at ht
  obtain ⟨i, ⟨hi0, hin⟩, rfl⟩ := ht
  have hn : (0 : ℝ) < n := by exact_mod_cast (hi0.trans hin)
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hin' : (i : ℝ) < n := by exact_mod_cast hin
  constructor
  · positivity
  · rw [div_lt_iff₀ hn]; nlinarith

theorem diamond_subset (hθ : 0 < θ) : diamondO θ n ⊆ Jθ θ := by
  rintro ψ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | h)
  · have := mem_mesh hθ ht; exact al_mem_Jθ ⟨this.1.le, this.2.le⟩
  · have := mem_mesh hθ ht; exact be_mem_Jθ ⟨this.1.le, this.2.le⟩
  · rw [mem_singleton_iff] at h; rw [h]; exact pi_div_two_mem_Jθ hθ.le

theorem al_lt {t : ℝ} (ht : t < θ) : al θ t < π / 2 := by simp only [al]; linarith

theorem lt_be {t : ℝ} (ht : 0 < t) : π / 2 < be t := by simp only [be]; linarith

/-- The constraint values of `C⁺_η`. -/
def cval (K : Set ℝ²) (ψ₀ η ψ : ℝ) : ℝ := supportFn K ψ + if ψ = ψ₀ then η else 0

theorem raise_eq (K : Set ℝ²) (ψ₀ η : ℝ) :
    raiseO θ n K ψ₀ η = Hstrip ∩ ⋂ ψ ∈ diamondO θ n, hpLe ψ (cval K ψ₀ η ψ) := rfl

theorem subset_raise (hK : IsCapI θ K) {ψ₀ η : ℝ} (hη : 0 ≤ η) :
    K ⊆ raiseO θ n K ψ₀ η := by
  intro p hp
  refine ⟨hK.subset hp, ?_⟩
  simp only [mem_iInter₂]
  intro ψ _
  show ⟪p, u ψ⟫ ≤ _
  have := le_supportFn hK.isCompact hp ψ
  split_ifs <;> linarith

theorem isClosed_raise (K : Set ℝ²) (ψ₀ η : ℝ) : IsClosed (raiseO θ n K ψ₀ η) :=
  isClosed_Hstrip.inter (isClosed_biInter fun ψ _ => isClosed_hpLe ψ _)

theorem convex_raise (K : Set ℝ²) (ψ₀ η : ℝ) : Convex ℝ (raiseO θ n K ψ₀ η) :=
  convex_Hstrip.inter (convex_iInter₂ fun ψ _ => convex_hpLe ψ _)

theorem continuous_mk : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²) := by fun_prop

/-- `C⁺_η` is bounded: the strip and the two walls at the first mesh angle confine it to a box. -/
theorem isCompact_raise (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (K : Set ℝ²) (ψ₀ η : ℝ) :
    IsCompact (raiseO θ n K ψ₀ η) := by
  set t₁ : ℝ := (1 : ℕ) * θ / n with ht₁
  have hmem : t₁ ∈ meshO θ n := Finset.mem_image.2 ⟨1, Finset.mem_Ioo.2 ⟨one_pos, by omega⟩, rfl⟩
  have ht := mem_mesh (by linarith [pi_pos]) hmem
  set a := al θ t₁
  set b := be t₁
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by simp only [a, al]; linarith [ht.1, ht.2],
    al_lt ht.2⟩
  have hcb : cos b < 0 := cos_neg_of_pi_div_two_lt_of_lt (lt_be ht.1)
    (by simp only [b, be]; linarith [ht.2])
  set ca := cval K ψ₀ η a
  set cb := cval K ψ₀ η b
  set M := (|ca| + 1) / cos a + (|cb| + 1) / (-cos b) with hM
  have hsub : raiseO θ n K ψ₀ η ⊆
      (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) '' (Icc (-M) M ×ˢ Icc 0 1) := by
    intro z hz
    have hS := hz.1
    have hz' := mem_iInter₂.1 hz.2
    have hA : ⟪z, u a⟫ ≤ ca := hz' a (Or.inl (Or.inl ⟨t₁, hmem, rfl⟩))
    have hB : ⟪z, u b⟫ ≤ cb := hz' b (Or.inl (Or.inr ⟨t₁, hmem, rfl⟩))
    rw [inner_u_decomp] at hA hB
    have hsa := abs_le.1 (abs_sin_le_one a)
    have hsb := abs_le.1 (abs_sin_le_one b)
    have hz1 := hS.1
    have hz2 := hS.2
    have hza : z 1 * sin a ≥ -1 := by nlinarith
    have hzb : z 1 * sin b ≥ -1 := by nlinarith
    have hup : z 0 ≤ (|ca| + 1) / cos a := by
      rw [le_div_iff₀ hca]; linarith [le_abs_self ca]
    have hlo : -((|cb| + 1) / (-cos b)) ≤ z 0 := by
      rw [neg_le, le_div_iff₀ (by linarith)]; nlinarith [le_abs_self cb]
    have hpa : 0 ≤ (|ca| + 1) / cos a := by positivity
    have hpb : 0 ≤ (|cb| + 1) / (-cos b) := div_nonneg (by positivity) (by linarith)
    refine ⟨(z 0, z 1), ⟨⟨by linarith, by linarith⟩, ⟨hz1, hz2⟩⟩, ?_⟩
    ext i; fin_cases i <;> simp
  exact ((isCompact_Icc.prod isCompact_Icc).image continuous_mk).of_isClosed_subset
    (isClosed_raise K ψ₀ η) hsub

theorem supp_raise_ne (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    {ψ₀ η : ℝ} (hη : 0 ≤ η) {ψ : ℝ} (hψ : ψ ∈ diamondO θ n) (hne : ψ ≠ ψ₀) :
    supportFn (raiseO θ n K ψ₀ η) ψ = supportFn K ψ := by
  have hc := isCompact_raise h0 h1 hn K ψ₀ η
  have hsub := subset_raise (n := n) hK (ψ₀ := ψ₀) hη
  have hne' : (raiseO θ n K ψ₀ η).Nonempty := hK.nonempty.mono hsub
  refine le_antisymm ?_ ?_
  · refine (supportFn_le_iff hc hne' ψ _).2 fun p hp => ?_
    have := mem_iInter₂.1 hp.2 ψ hψ
    simp only [hne, if_false, add_zero] at this
    exact this
  · obtain ⟨p, hp, hpe⟩ := exists_supportFn_eq hK.isCompact hK.nonempty ψ
    rw [← hpe]; exact le_supportFn hc (hsub hp) ψ

theorem supp_raise_le (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    {ψ₀ η : ℝ} (hη : 0 ≤ η) (hψ : ψ₀ ∈ diamondO θ n) :
    supportFn K ψ₀ ≤ supportFn (raiseO θ n K ψ₀ η) ψ₀ ∧
      supportFn (raiseO θ n K ψ₀ η) ψ₀ ≤ supportFn K ψ₀ + η := by
  have hc := isCompact_raise h0 h1 hn K ψ₀ η
  have hsub := subset_raise (n := n) hK (ψ₀ := ψ₀) hη
  have hne' : (raiseO θ n K ψ₀ η).Nonempty := hK.nonempty.mono hsub
  constructor
  · obtain ⟨p, hp, hpe⟩ := exists_supportFn_eq hK.isCompact hK.nonempty ψ₀
    rw [← hpe]; exact le_supportFn hc (hsub hp) ψ₀
  · refine (supportFn_le_iff hc hne' ψ₀ _).2 fun p hp => ?_
    have := mem_iInter₂.1 hp.2 ψ₀ hψ
    simp only [if_true] at this
    exact this

/-- `C⁺_η` is a polygon cap. -/
theorem raise_isPolyCap (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    {ψ₀ η : ℝ} (hη : 0 ≤ η) (hψ₀ : ψ₀ ≠ π / 2) : IsPolyCapO θ n (raiseO θ n K ψ₀ η) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hc := isCompact_raise h0 h1 hn K ψ₀ η
  have hsub := subset_raise (n := n) hK (ψ₀ := ψ₀) hη
  have hne' : (raiseO θ n K ψ₀ η).Nonempty := hK.nonempty.mono hsub
  set R := raiseO θ n K ψ₀ η with hR
  have hle : ∀ ψ ∈ diamondO θ n, supportFn R ψ ≤ cval K ψ₀ η ψ := fun ψ hψ =>
    (supportFn_le_iff hc hne' ψ _).2 fun p hp => mem_iInter₂.1 hp.2 ψ hψ
  have hback : ∀ z, z ∈ Hstrip → (∀ ψ ∈ diamondO θ n, ⟪z, u ψ⟫ ≤ supportFn R ψ) → z ∈ R :=
    fun z hz hψ => ⟨hz, mem_iInter₂.2 fun ψ hψ' => (hψ ψ hψ').trans (hle ψ hψ')⟩
  have htop : supportFn R (π / 2) = 1 := by
    rw [supp_raise_ne h0 h1 hn hK hη (Or.inr rfl) (Ne.symm hψ₀)]; exact hK.supp_top
  refine ⟨⟨convex_raise K ψ₀ η, hc, hne', fun z hz => hz.1, htop, ?_⟩, ?_⟩
  · ext z
    refine ⟨fun hz => ⟨hz.1, mem_iInter₂.2 fun ψ _ => le_supportFn hc hz ψ⟩, fun hz => ?_⟩
    exact hback z hz.1 fun ψ hψ => mem_iInter₂.1 hz.2 ψ (diamond_subset hθ hψ)
  · ext z
    refine ⟨fun hz => ⟨hz.1, mem_iInter₂.2 fun ψ _ => le_supportFn hc hz ψ⟩, fun hz => ?_⟩
    exact hback z hz.1 fun ψ hψ => mem_iInter₂.1 hz.2 ψ hψ

/-- **The polygon tends to `K` as `r ↓ 0`**: if `K ⊆ int B`, then `C⁺_r ⊆ int B` for all small
`r > 0`. The sets `C⁺_r` decrease to `K`, which is cut out by its sampled supports. -/
theorem eventually_raise_subset (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n)
    (hK : IsPolyCapO θ n K) {B : Set ℝ²} (hB : K ⊆ interior B) (ψ₀ : ℝ) :
    ∃ r₀ > 0, ∀ η, 0 ≤ η → η ≤ r₀ → raiseO θ n K ψ₀ η ⊆ B := by
  have hmono : ∀ η η', η ≤ η' → raiseO θ n K ψ₀ η ⊆ raiseO θ n K ψ₀ η' := by
    intro η η' h z hz
    refine ⟨hz.1, mem_iInter₂.2 fun ψ hψ => ?_⟩
    have := mem_iInter₂.1 hz.2 ψ hψ
    change ⟪z, u ψ⟫ ≤ supportFn K ψ + (if ψ = ψ₀ then η else 0) at this
    show ⟪z, u ψ⟫ ≤ supportFn K ψ + (if ψ = ψ₀ then η' else 0)
    split_ifs at this ⊢ <;> linarith
  set T : ℕ → Set ℝ² := fun m => raiseO θ n K ψ₀ (1 / ((m : ℝ) + 1)) \ interior B with hT
  have hTd : ∀ m, T (m + 1) ⊆ T m := fun m z hz =>
    ⟨hmono _ _ (by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith) hz.1, hz.2⟩
  have hTc : ∀ m, IsCompact (T m) := fun m =>
    (isCompact_raise h0 h1 hn K ψ₀ _).diff isOpen_interior
  by_contra hcon
  push Not at hcon
  have hTn : ∀ m, (T m).Nonempty := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨η, hη0, hηr, hns⟩ := hcon _ hpos
    rw [not_subset] at hns
    obtain ⟨z, hz, hzB⟩ := hns
    exact ⟨z, hmono _ _ hηr hz, fun h => hzB (interior_subset h)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hTd hTn
    (hTc 0) fun m => (hTc m).isClosed
  rw [mem_iInter] at hz
  -- `z` satisfies every constraint of `K`, so `z ∈ K ⊆ int B`.
  have hzK : z ∈ K := by
    rw [hK.2]
    refine ⟨(hz 0).1.1, mem_iInter₂.2 fun ψ hψ => ?_⟩
    show ⟪z, u ψ⟫ ≤ supportFn K ψ
    have hall : ∀ m : ℕ, ⟪z, u ψ⟫ ≤ supportFn K ψ + 1 / ((m : ℝ) + 1) := by
      intro m
      have := mem_iInter₂.1 (hz m).1.2 ψ hψ
      change ⟪z, u ψ⟫ ≤ supportFn K ψ + (if ψ = ψ₀ then 1 / ((m : ℝ) + 1) else 0) at this
      split_ifs at this
      · exact this
      · linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    linarith [hall m]
  exact (hz 0).2 (hB hzK)

/-- **The variation bound (12.2)** for one raised support. -/
theorem penalty_raise_le (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    {Kstar : Set ℝ²} {e : ℝ} (he : ∀ ψ, |supportFn K ψ - supportFn Kstar ψ| ≤ e)
    {t₀ : ℝ} (ht₀ : t₀ ∈ meshO θ n) {ψ₀ : ℝ} (hψ₀ : ψ₀ ∈ ({al θ t₀, be t₀} : Set ℝ))
    {η : ℝ} (hη : 0 ≤ η) :
    penaltyO θ n Kstar (raiseO θ n K ψ₀ η) - penaltyO θ n Kstar K ≤
      θ / n * (2 * e * η + η ^ 2) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  set R := raiseO θ n K ψ₀ η
  have hψd : ψ₀ ∈ diamondO θ n := by
    rcases hψ₀ with h | h
    · exact Or.inl (Or.inl ⟨t₀, ht₀, h.symm⟩)
    · exact Or.inl (Or.inr ⟨t₀, ht₀, (mem_singleton_iff.1 h).symm⟩)
  have hsame : ∀ ψ ∈ diamondO θ n, ψ ≠ ψ₀ → supportFn R ψ = supportFn K ψ :=
    fun ψ hψ hne => supp_raise_ne h0 h1 hn hK hη hψ hne
  obtain ⟨hlo, hhi⟩ := supp_raise_le h0 h1 hn hK hη hψd
  unfold penaltyO
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hθ.le (Nat.cast_nonneg _))
  have hal : ∀ t ∈ meshO θ n, al θ t ∈ diamondO θ n := fun t ht => Or.inl (Or.inl ⟨t, ht, rfl⟩)
  have hbe : ∀ t ∈ meshO θ n, be t ∈ diamondO θ n := fun t ht => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  have hal_ne_be : ∀ t ∈ meshO θ n, ∀ t' ∈ meshO θ n, al θ t ≠ be t' := fun t ht t' ht' h => by
    have := al_lt (mem_mesh hθ ht).2
    have := lt_be (mem_mesh hθ ht').1
    linarith
  rw [Finset.sum_eq_single_of_mem t₀ ht₀]
  · have hd := abs_le.1 (he ψ₀)
    rcases hψ₀ with h | h
    · subst h
      rw [hsame (be t₀) (hbe t₀ ht₀) (Ne.symm (hal_ne_be t₀ ht₀ t₀ ht₀))]
      nlinarith
    · rw [mem_singleton_iff] at h
      subst h
      rw [hsame (al θ t₀) (hal t₀ ht₀) (hal_ne_be t₀ ht₀ t₀ ht₀)]
      nlinarith
  · intro t ht hne
    have h1' : al θ t ≠ ψ₀ := by
      rcases hψ₀ with h | h
      · rw [h]; intro he'; simp only [al] at he'; exact hne (by linarith)
      · rw [mem_singleton_iff.1 h]; exact hal_ne_be t ht t₀ ht₀
    have h2' : be t ≠ ψ₀ := by
      rcases hψ₀ with h | h
      · rw [h]; exact Ne.symm (hal_ne_be t₀ ht₀ t ht)
      · rw [mem_singleton_iff.1 h]; intro he'; simp only [be] at he'; exact hne (by linarith)
    rw [hsame _ (hal t ht) h1', hsame _ (hbe t ht) h2']
    ring

/-- **(20.4) for a penalized maximizer** inside the box, with `ε = 2e`, where `e` bounds
`|h_K − h_{K*}|`. -/
theorem firstVar_of_penalMax (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) {Kstar B : Set ℝ²}
    (hP : IsPenalMaxO θ n Kstar B K) (hint : K ⊆ interior B) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ ψ, |supportFn K ψ - supportFn Kstar ψ| ≤ e) : FirstVar204 θ n (2 * e) K := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < θ / n := div_pos hθ hnpos
  intro t ht ψ₀ hψ₀ ε' hε'
  have hψ2 : ψ₀ ≠ π / 2 := by
    rcases hψ₀ with h | h
    · rw [h]; exact (al_lt (mem_mesh hθ ht).2).ne
    · rw [mem_singleton_iff.1 h]; exact (lt_be (mem_mesh hθ ht).1).ne'
  obtain ⟨r₀, hr₀, hsub⟩ := eventually_raise_subset h0 h1 hn hP.1 hint ψ₀
  set r₁ := min r₀ ((ε' - 2 * e * (θ / n)) / (θ / n)) with hr₁
  have hgap : 0 < (ε' - 2 * e * (θ / n)) / (θ / n) := div_pos (by linarith) hδ
  have hr₁0 : 0 < r₁ := lt_min hr₀ hgap
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 r₁ := Ioo_mem_nhdsGT hr₁0
  filter_upwards [hev] with η hη
  have hη0 := hη.1
  have hmax := hP.2.2 _ (raise_isPolyCap h0 h1 hn hP.1.1 hη0.le hψ2)
    (hsub η hη0.le ((hη.2.le).trans (min_le_left _ _)))
  have hpen := penalty_raise_le h0 h1 hn hP.1.1 he ht hψ₀ hη0.le
  rw [div_le_iff₀ hη0]
  have hηb : η ≤ (ε' - 2 * e * (θ / n)) / (θ / n) := hη.2.le.trans (min_le_right _ _)
  rw [le_div_iff₀ hδ] at hηb
  nlinarith

end R2031

open R2031 in
/-- **Proposition 20.3.1** from the obtuse Lemma 12.2.3. -/
theorem prop2031_of (h1223 : Lem1223O) : Prop2031 := by
  intro θ h0 h1 K hK harea
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  obtain ⟨B, -, hint, hex, hconv⟩ := h1223 θ h0 h1 K hK harea
  choose Ks hKs using hex
  obtain ⟨htend, hmu⟩ := hconv Ks hKs
  obtain ⟨r, hr, hthick⟩ := hK.isCompact.exists_thickening_subset_open isOpen_interior hint
  have hev : ∀ᶠ k in atTop, Ks k ⊆ interior B := by
    filter_upwards [(tendsto_order.1 htend).2 r hr] with k hk
    intro z hz
    have hKk := (hKs k).1.1
    have hfin : Metric.hausdorffEDist (Ks k) K ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hKk.nonempty hK.nonempty
        hKk.isCompact.isBounded hK.isCompact.isBounded
    refine hthick ((Metric.mem_thickening_iff_infDist_lt hK.nonempty).2 ?_)
    exact (Metric.infDist_le_hausdorffDist_of_mem hz hfin).trans_lt hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hn : ∀ i : ℕ, 2 ≤ 2 ^ (i + N + 2) := fun i =>
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (i + N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htend' := htend.comp (tendsto_add_atTop_nat N)
  refine ⟨hK.isCompact, hK.nonempty, fun i => i + N, fun i => Ks (i + N),
    fun i => 2 * Metric.hausdorffDist (Ks (i + N)) K, ?_, fun i => (hKs (i + N)).1, htend',
    fun i => hmu (i + N), fun i => mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg,
    fun i => ?_, ?_⟩
  · intro a b hab; simp only; omega
  · have hKk := (hKs (i + N)).1.1
    exact firstVar_of_penalMax h0 hπ (hn i) (hKs (i + N)) (hN (i + N) (by omega))
      Metric.hausdorffDist_nonneg fun ψ =>
        abs_supportFn_sub_le_hausdorffDist hKk.isCompact hK.isCompact hKk.nonempty hK.nonempty ψ
  · simpa using htend'.const_mul 2

end AngledSofa.Obtuse.PatternI.C2076
