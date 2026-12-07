# Formalization notes: Chapters 3–4

These notes are adapted from the Chapter 3 and Chapter 4 formalizations by John M. Davis ([@texasautiger](https://github.com/texasautiger)); see the source links in the README.

# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 3.
Each entry names the Lean declaration that carries the decision.

`TimeScale.IsCrdDelta` bundles delta differentiability on `T.kappa` with
rd-continuity of the derivative on the nonempty first truncated time scale.
`TimeScale.IsCrdDelta2` repeats that condition for the first derivative.
These conditions are sensitive to endpoints of truncated scales. For example, on
`T = [0, 1] ∪ {2, 3}`, let `f` be zero on `[0, 1]` and one at `2` and `3`.
Then `f` satisfies `IsCrdDelta` on `T`, and `σ(t) ∈ T.kappa` for every
`t ∈ kappaN T 2`, but its derivative jumps at `1` on the second truncation.
Consequently, that jump condition alone cannot imply `IsCrdDelta` on `T.kappaScale 1`.
Even `IsCrdDelta` is not closed under products in general: on
`T = [0, 1] ∪ {2}`, the identity satisfies both predicates, whereas the delta
derivative of its square is `2t` for `t < 1` and `3` at `1`, hence is not
continuous at the maximum of `T.kappa = [0, 1]`. Thus neither predicate is
closed under products without additional hypotheses.

When checking a suspected literature erratum, prefer a counterexample satisfying all
the theorem's hypotheses simultaneously; a counterexample to one conclusion in isolation
may fail another standing hypothesis.

## Corrections and reconstructions (agreed with John M. Davis, 2026-12-03)

1. **Rebuilt formulas.** The text extract of the book used for the scaffold lost several
   displayed formulas. They were rebuilt from the surrounding proofs and should be compared
   with the printed page when convenient:
   - Lemma 3.9 (i)–(iii): `W = y₁^σ y₂^Δ - y₁^Δ y₂^σ`, `W^Δ = y₁^σ y₂^ΔΔ - y₁^ΔΔ y₂^σ`,
     `W^Δ = (-p + μq) W` (`TimeScale.SecondOrder.wronskian_eq_sigma`, `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian`,
     `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian_of_isSolution`).
   - Equation (3.6): `x^ΔΔ + p x^{Δσ} + q x^σ = 0` (`TimeScale.SecondOrder.IsSolutionSigma`).
   - Equation (3.29) and `z^⟨2⟩ = z²/(1 + μz)` (`TimeScale.SecondOrder.angleSq`,
     `TimeScale.SecondOrder.isSolutionSigma_deltaExp_of_riccati`).
   - Equations (3.30)/(3.31) and Lemma 3.52 (iii): `(p ± q)^⟨2⟩ = q² - p²`
     (`TimeScale.SecondOrder.Cond331`, `TimeScale.SecondOrder.pospisil_lemma`).
   - The solution formulas of Theorems 3.16, 3.24 and the four parts of Theorem 3.99
     (`TimeScale.SecondOrder.fundamental_deltaExp`, `TimeScale.SecondOrder.fundamental_coshΔ_mul_deltaExp`, `TimeScale.Laplace.shifting`).

2. **Theorem 3.34, Wronskian.** The text gives the Wronskian of `e_p` and
   `e_p ∫ 1/(1 + pμ)` as `e_{μα²/4}(·, t₀)`. By Abel's theorem (Theorem 3.10) it is
   `e_{μβ-α}(·, t₀) = e_{μα²/4-α}(·, t₀)`; on `T = ℝ` the printed form gives `1` instead of
   `e^{-α(t-t₀)}`. Lean states the Abel form (`TimeScale.SecondOrder.fundamental_reductionOfOrder`).

3. **Theorem 3.112 hypotheses.** Parts (vi)–(viii) divide by `α² - β²`, so the hypothesis
   `α ≠ β` is strengthened to `α² ≠ β²` (`TimeScale.Laplace.conv_sinΔ_sinΔ`, `TimeScale.Laplace.conv_cosΔ_cosΔ`,
   `TimeScale.Laplace.conv_sinΔ_cosΔ`). Parts (ix)–(x) are wrong as printed off `T = ℝ`: see item 9.
   Parts (xi)–(xii) were transcribed from the printed page (p. 132, supplied by John
   2026-12-03); they hold as printed (`TimeScale.Laplace.conv_sinΔ_taylorMono`,
   `TimeScale.Laplace.conv_cosΔ_taylorMono`). The two parity cases share one sum, since the book's upper
   limits are `k/2` and `(k+1)/2 - 1` in natural-number division (`TimeScale.Laplace.sinTaylorRHS`,
   `TimeScale.Laplace.cosTaylorRHS`).

4. **Initial point in `T^κ` for the IVP formulas (agreed 2026-12-03).** Theorems 3.24, 3.32
   and 3.34 state `t₀ ∈ T`, but the initial condition `y^Δ(t₀) = y₀'` only makes sense where
   `y^Δ(t₀)` is determined, i.e. `t₀ ∈ T^κ` (at a left-scattered maximum every value is a
   `Δ`-derivative). Lean takes `t₀ ∈ T^κ` in these theorems, as the book already does in
   Theorem 3.16 (`TimeScale.SecondOrder.fundamental_coshΔ_mul_deltaExp`, `TimeScale.SecondOrder.fundamental_cosΔ_mul_deltaExp`,
   `TimeScale.SecondOrder.fundamental_reductionOfOrder`). For the same reason the Wronskian formula in
   Theorem 3.16 is stated on `T^κ` (`TimeScale.SecondOrder.fundamental_deltaExp`).

5. **`p ∈ C_rd` in Lemmas 3.18 and 3.26.** The book's standing hypothesis `p ∈ C_rd`
   (Definition 3.17) is an explicit argument of `TimeScale.SecondOrder.hasDeltaDerivAt_coshΔ`,
   `TimeScale.SecondOrder.coshΔ_sq_sub_sinhΔ_sq`, `TimeScale.SecondOrder.hasDeltaDerivAt_cosΔ`, `TimeScale.SecondOrder.cosΔ_sq_add_sinΔ_sq`;
   it does not follow from `∓μp² ∈ ℛ`.

6. **Theorem 3.63.** The regressivity condition (3.36) is kept as a hypothesis (`_hreg`) to
   match the book, but the proof does not use it: the hypotheses `λᵢ/t ∈ ℛ` are what is needed
   (`TimeScale.SecondOrder.eulerCauchy_fundamental`).

7. **Theorem 3.73, rd-continuity of the integrand.** The book differentiates
   `∫_{t₀}^t (y₁^σ y₂(t) - y₂^σ y₁(t)) g / W^σ Δτ` without comment. In Lean the integrand must
   be rd-continuous before the integral can be differentiated, and `1/W^σ` is not obviously so.
   The proof replaces `W(σ(τ))` on `T^{κ²}` by its Abel form `e_{-p+μq}(σ(τ), b) W(b)`
   (Theorem 3.10) and notes that values outside `T^{κ²}` do not affect rd-continuity
   (`TimeScale.SecondOrder.isRdContinuous_div_wronskian_sigma`). The theorem takes `t₀ ∈ T^κ`, as in the book
   (`TimeScale.SecondOrder.variationOfParameters`).

8. **§3.10, limits along `T`.** The improper integral and all limits "as `t → ∞`" are taken
   along `t ∈ T` (`TimeScale.Laplace.atTopT`), since values off `T` are meaningless. Theorem 3.84 takes
   `T` to be a `T₀` (`TimeScale.Laplace.HasLaplace.linear`). Parts (iii)–(iv) of the Shifting Theorem 3.99
   assume `α ± β ∈ ℛ`, which is equivalent to `-μr² ∈ ℛ` for `r = β/(1 + μα)`, i.e. to
   `sinh_r`, `cosh_r` being defined (`TimeScale.Laplace.shifting`).

9. **Theorem 3.112 (ix)–(x) corrected (found 2026-12-03).** The printed
   `(sin_α * sin_α)(t) = sin_α(t, 0)/(2α) - (t/2) cos_α(t, 0)` and
   `(cos_α * cos_α)(t) = sin_α(t, 0)/(2α) + (t/2) cos_α(t, 0)` hold on `T = ℝ` only (on `ℤ`
   they already fail at `t = 2`). The correct general forms replace `t cos_α(t, 0)/2` by
   `(e_{iα}(t, 0) ∫₀^t 1/(1 + iαμ) Δs + e_{-iα}(t, 0) ∫₀^t 1/(1 - iαμ) Δs)/4`, which follows
   from Theorem 3.112 (ii) (`TimeScale.Laplace.conv_sinΔ_self`, `TimeScale.Laplace.conv_cosΔ_self`).

10. **Theorem 3.106 and Corollary 3.110: hypotheses and the `h_k` cases.** Both are proved for
   every kernel `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k` (`TimeScale.Laplace.hasLaplace_conv`,
   `TimeScale.Laplace.conv_comm`). For each exponent `λ` of an exponential-type kernel the convolution
   theorem assumes `e_λ e_{⊖z} → 0` and `(e_λ * g) e_{⊖z} → 0`, which is what the book's proof
   uses through Theorem 3.87 and Example 3.91; for `h_k` it assumes `h_j e_{⊖z} → 0` and
   `(h_j * g) e_{⊖z} → 0` for `j ≤ k` (Theorems 3.89, 3.90). The `h_k` cases were first deferred
   (2026-12-03) and then completed after Theorem 1.117 was formalized (item 11). The book's
   proofs of these cases use Chapter 5 (the variation of constants formula, Theorem 5.119, and
   uniqueness for higher-order IVPs). We use instead:
   - `(h_{k+1} * g)^Δ = h_k * g` and `(h_0 * g)(t) = ∫₀^t g`, from Theorem 1.117
     (`TimeScale.Laplace.hasDeltaDerivAt_conv_taylorMono_succ`, `TimeScale.Laplace.conv_taylorMono_succ_eq`), so
     `ℒ{h_k * g} = ℒ{g}/z^{k+1}` follows from Theorem 3.89 (`TimeScale.Laplace.hasLaplace_conv_taylorMono`);
   - `h_m * h_n = h_{m+n+1}` (`TimeScale.Laplace.conv_taylorMono_taylorMono`), which is symmetric in `m, n`;
   - `h_k * e_α = e_α * h_k`, both being the right-hand side of Theorem 3.112 (iii) for `α ≠ 0`
     and `h_{k+1}` for `α = 0` (`TimeScale.Laplace.conv_taylorMono_deltaExp`).

11. **Theorem 1.117: hypotheses.** `TimeScales/Leibniz.lean` proves Theorem 1.117 (i) and (ii)
   (`TimeScale.hasDeltaDerivAt_deltaIntegral_param`,
   `TimeScale.hasDeltaDerivAt_deltaIntegral_param_left`) under weaker hypotheses than printed,
   and the printed form as a corollary (`..._of_continuousWithinAt`). Continuity of `f` at
   `(t, t)` is only assumed when `σ(t) = t`; at a right-scattered `t`, boundedness of `f` near
   `(t, t)` suffices. This matters for the book's own application: for
   `f(t, s) = h_k(t, σ(s)) g(s)` with `g` rd-continuous, `f` is not continuous at `(t, t)` when
   `t` is right-scattered and left-dense (`σ(s) → t ≠ σ(t)` as `s → t⁻`), so the printed
   hypothesis fails there although the conclusion holds. The uniform estimate is assumed for
   `r ∈ [a, t)` (the book: `[a, σ(t)]`), and the integrability of `f(s, ·)`, implicit in the
   book, is assumed as rd-continuity. The proof splits `∫_a^s f(s, ·) = ∫_a^t f(s, ·) +
   ∫_t^s f(s, ·)` instead of following the printed estimate. The supporting facts about `h_k`
   (`|h_k(t, s)| ≤ |t - s|^k` and local Lipschitz bounds in each variable, hence continuity
   of `h_k(t, ·)`) are in `TimeScales/TaylorMonomials.lean`.

12. **Theorems 1.119–1.120, neighborhood-local hypotheses and `liminf`/`limsup`.**
    `TimeScales/Limits.lean` formalizes both Theorem 1.119 (zero-over-zero, including the
    explicit `EReal` `liminf`/`limsup` sandwich `TimeScale.lhopital_zero_zero_liminf_limsup_leftLimit`
    and `TimeScale.lhopital_zero_zero_liminf_limsup_atTop` for either sign `g' < 0` or `0 < g'`)
    and Theorem 1.120 (infinity form) under neighborhood-local hypotheses: `Δ`-differentiability
    of `f, g`, pointwise rd-continuity (`TimeScale.IsRdContinuousAt`) of `f', g'`, and the sign
    condition on `g'` are assumed only eventually along `T.leftLimitFilter t₀` (i.e., on some
    left neighborhood `L_ε(t₀)`) or along `T.atTopFilter` (i.e., on some `T ∩ Ioi M`). The
    interval estimates use interval-local FTC and monotonicity helpers
    (`TimeScale.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on`, `TimeScale.deltaIntegral_mono_on`,
    `TimeScale.monotoneOn_Icc_of_deltaDeriv_nonneg`) on compact subintervals `[s, t] ∩ T`, and
    positivity `g > 0` in Theorem 1.119 (for `g' < 0`) is deduced automatically from `g → 0`
    and `g' < 0` rather than assumed separately.

## Other formalization choices

- **Theorem 3.45** is stated in `TimeScales/SecondOrder/NonconstantCoeff.lean` (not with §3.4) because it is
  proved from Theorems 3.49 and 3.50 (`z = q` solves the Riccati equation (3.29)). The second
  half (every solution is a combination) is proved on `T^κ` via Theorems 3.12 and 3.7.
- **Proof notes.** Theorem 3.7 also covers the degenerate case `T^{κ²} = ∅` (then
  `T^κ` has at most one point). Theorems 3.24 and 3.32 are proved by writing
  `cosh_{q/(1+μp)} e_p`, `sinh_{q/(1+μp)} e_p` (and the trigonometric analogues) as combinations
  of `e_{p±q}` (`e_{p±iq}`), using `p ⊕ ±q/(1+μp) = p ± q`, and then reusing Theorem 3.16.
- **`T^{κ²}` vs. `TimeScale.kappaN T 2` (Definition 1.27).** Bohner & Peterson's inductive
  truncation `T^{κ^{n+1}} = (T^{κ^n})^κ` is formalized in `TimeScales/Taylor.lean` via the
  set-level truncation operator `TimeScale.truncate` as `TimeScale.kappaN T n`, with higher
  derivatives `TimeScale.iterDeltaDeriv` taken on the restricted time scales `T^{κ^k}`
  (`TimeScale.kappaScale`). In Chapters 3–4, second derivatives in `IsTwiceDeltaDiff`, `IsInD`,
  `L2`, `L`, `IsSolutionSigma`, and boundary operators (`endBC`) are evaluated on `T` itself
  (and involve `x^Δ(σ(t))` or `x(σ(t))`), so Chapters 3–4 retain the strict shift set
  `TimeScale.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}` (`TimeScale.SecondOrder.kappa2`). Always
  `kappa2 T ⊆ kappaN T 2` (`TimeScale.kappa2_subset_kappaN_two`), and equality holds if and
  only if `T` has no left-dense point whose forward jump leaves `T^κ`
  (`TimeScale.kappa2_eq_kappaN_two_iff`, e.g. whenever `T^κ = T` or `ρ(max T)` is not
  left-dense). On a mixed scale such as `T = [0, 1] ∪ {2}`, `1 ∈ kappaN T 2 = [0, 1]` while
  `1 ∉ kappa2 T = [0, 1)`: at `t = 1`, `σ_T(1) = 2 ∉ T^κ`, and evaluating `L x(1) =
  (p x^Δ)^{Δ_{T^κ}}(1) + q(1) x(σ_T(1)) = 0` would contradict global IVP existence (Theorem 4.5,
  e.g. `x'' + x = 0`, `x(0) = 1`, `x'(0) = 0`), while `endBC` evaluates `x^Δ(σ_T(1)) = x^Δ(2)`
  outside `T^κ`. For `T` unbounded above, `kappa2 T = kappaN T 2 = T^κ = T`. At a point of
  `T^κ ∖ kappa2 T` the Chapters 3–4 equations place no constraint on `y^Δ`, so Theorem 3.4 and
  Abel's theorems (3.10, 3.13, 3.14) take `t₀ ∈ kappa2 T` rather than the book's `t₀ ∈ T^κ`.
- **Theorem 3.4** is proved in its uniqueness form only (`TimeScale.SecondOrder.IsSolution.eq_of_initial`).
  The book derives it from Corollary 5.90 (Chapter 5); existence is deferred.
- **Scalars.** All functions are `ℂ`-valued, as in TimeScales' `deltaExp`; the book's real
  hypotheses appear where needed (Theorems 3.24, 3.31, 3.32, 3.66, 3.99, 3.112).
- **Euler–Cauchy (§3.7)** equations are divided by `tσ(t) > 0` and stated as `L₂ y = 0` with
  `p = a/σ`, `q = b/(tσ)`.
- **Laplace transform (§3.10).** Inputs are assumed rd-continuous (the book: regulated). The
  book's "suitable assumptions" (3.52), (3.54), (3.55) are explicit limit hypotheses; for
  Theorem 3.90 the hypothesis is the limit for every `h_i`, `i ≤ k`, which is what the proof
  uses. Theorem 3.99 assumes `ShiftHyp` (the transform exists and `x e_{⊖z}`,
  `x^Δ e_{⊖z}` tend to `0`); it is proved, as in the book, by transforming the second order
  equation that `e_α sin_r` etc. satisfy.
- **Definition 3.77** (`TimeScale.SecondOrder.CanBeAnnihilated`) quantifies over the inductive
  truncated domain `t ∈ TimeScale.kappaN T n` matching Bohner & Peterson Definition 1.27.
- **Taylor monomials** `h_k` (§1.6) are defined for complex-valued functions in
  `TimeScale.taylorMono`; `TimeScale.hPoly` gives the real-valued version.

---

# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 4.
Each entry names the Lean declaration that carries the decision.

The scaffold was written from a text extract of the book in which many displayed formulas are
lost or garbled; reconstructed formulas are marked as such and should be compared with the
printed page.

## Setting

1. **Real-valued functions.** Chapter 4 is about real equations (orderings, positivity,
   oscillation), so all functions are `ℝ → ℝ` (Chapter 3 used `ℂ`). The Wronskian and the
   Lagrange bracket are new real-valued definitions (`TimeScale.SelfAdjoint.wronskian`,
   `TimeScale.SelfAdjoint.lagrangeBracket`).

2. **The domain `𝔻` (§4.1).** The book asks that `x^Δ` be continuous on `T^κ`. With `p` only
   rd-continuous this contradicts Theorem 4.5: where `p` jumps, continuity of both `x^Δ` and
   `p x^Δ` forces `x^Δ = 0` for every solution, so the initial value problem with `x^Δ(t₀) ≠ 0`
   has no solution (e.g. `T = [0, 1] ∪ {2, 3}`, `p = 1` on `[0, 1)`, `p(1) = 2`). We ask instead
   that the quasi-derivative `p x^Δ` be continuous on `T^κ` (`TimeScale.SelfAdjoint.IsInD`); for continuous `p`
   the two definitions agree.

3. **`T^{κ²}`** is `TimeScale.SecondOrder.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}` as in Chapter 3; `Lx = f` is
   required on `T^{κ²}`.

4. **Theorem 4.5** (`TimeScale.SelfAdjoint.exists_isSolution`, `TimeScale.SelfAdjoint.IsSolution.eq_of_initial`). The book
   cites Corollary 7.12 / Theorem 8.20; it is proved here directly for the system
   `x^Δ = y/p`, `y^Δ = -q x - (qμ/p) y + f` with `y = p x^Δ` (uniqueness by local estimates and
   induction on `T`, forward existence by Picard iteration in the norm `sup |X(t)|/e_{2K}(t, a)`,
   backward existence from forward existence and uniqueness by linear algebra; see
   `TimeScales/SelfAdjoint/Picard.lean`). The system matrix satisfies `det(I + μA) = 1`, which gives backward
   uniqueness. See also item 28. The initial point is taken in `T^κ` (the book: `T`), as in
   Chapter 3: at a left-scattered maximum `x^Δ(t₀)` is not determined by `x`.

28. **`1/p` must be rd-continuous** (found while proving Theorem 4.5). The book assumes only
    `p ∈ C_rd` and `p(t) ≠ 0`. At a left-dense, right-scattered point `p` may jump, and its left
    limit may be `0`; then Theorem 4.5 fails. Example: `T = [-1, 0] ∪ {1}`, `p(t) = -t` for
    `t < 0`, `p(0) = 1`, `q = 0`. Every solution of `(p x^Δ)^Δ = 0` on `[-1, 0)` has
    `p x^Δ = c`, so `x(t) = -c log|t| + d`, which is unbounded near `0` unless `c = 0`; the
    initial value problem with `x^Δ(-1/2) ≠ 0` has no solution. Corollary 7.12, which the book
    cites, needs the coefficient matrix (which contains `1/p`) to be rd-continuous. We add
    `1/p ∈ C_rd` to the standing hypotheses (`TimeScale.SelfAdjoint.SelfAdjointHyp.rdContinuous_inv_p`); it
    holds whenever `p` is continuous, or bounded away from `0`.

## §4.1

5. **Exercise 4.10 and Example 4.11** are not formalized: the definitions of `p` and `q` in
   Exercise 4.10 are lost in the text extract and could not be reconstructed reliably.

6. **Theorems 4.12 and 4.17** are stated as identities `Lx = e_α^σ (x^ΔΔ + a x^Δ + b x)` and
   `Lx = e_α (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}` (`TimeScale.SelfAdjoint.selfAdjoint_form`,
   `TimeScale.SelfAdjoint.selfAdjoint_form_sigma`), which is what "can be written in self-adjoint form" means.
   (4.3) is assumed on `T` (at a maximum `μ = 0`, so this is the same as on `T^κ`).

7. **Theorem 4.19 (Prüfer).** (4.11) and (4.12) were rebuilt from (4.13), (4.14) of the proof.
   Since `φ` need not be continuous, the theorem is stated for `S = x/ϱ = sin φ` and
   `C = p x^Δ/ϱ = cos φ`, and asserts their `Δ`-differentiability, implicit in the book
   (`TimeScale.SelfAdjoint.prufer`).

8. **Cauchy function (Definition 4.21).** Defined for `s ∈ T^κ` (the book: `T^{κ²}`), with
   `x^Δ(σ(s), s) = 1/p(σ(s))` required only when `σ(s) ∈ T^κ`. In the variation of constants
   formula `∫_a^t x(t, s) f(s) Δs` with `t = max T` left-scattered, `s = ρ(t) ∉ T^{κ²}` contributes
   `μ(ρ(t)) x(t, ρ(t)) f(ρ(t))`, so `x(σ(s), s) = 0` is needed there too
   (`TimeScale.SelfAdjoint.IsCauchyFunction`).

9. **Theorem 4.24** is proved from Theorem 4.33 (variation of parameters) instead of the
   Leibniz rule (Theorem 1.117), which avoids regularity questions for `x(t, s)` in `s`
   (`TimeScale.SelfAdjoint.variationOfConstants`).

## §4.2

10. **Generalized zeros in `[a, b]`** (Definition 4.35): `x(t) = 0` with `t ∈ [a, b]`, or a sign
    change between `ρ(t)` and `t` with `a < t ≤ b` (`TimeScale.SelfAdjoint.IsGenZeroIn`).

11. **(4.19) needs `p > 0`.** (4.17) gives `p + μz = p x^σ/x`, which is `p(t)` at a right-dense
    `t`; Theorems 4.36 and 4.43 claim `p + μz > 0` without a sign condition on `p` (false on
    `T = ℝ` for `p = -1`, `q = 0`, `x = 1`). The Riccati equation is stated for `p ≠ 0`, the
    inequality for `p > 0` (`TimeScale.SelfAdjoint.riccati_of_no_genZero`,
    `TimeScale.SelfAdjoint.p_add_mu_mul_pos_of_no_genZero`). The same applies to `ρ₂ = p u u^σ > 0` in
    Theorem 4.59 (`TimeScale.SelfAdjoint.polya_factorization_pos`), and to the remark after Definition 4.35
    that the principal solution satisfies `p x x^σ > 0` (on `T = ℝ` with `p = -1`, `q = 0` the
    principal solution at `a` is `x(t) = a - t` and `p x x^σ = -(t - a)² < 0`); `p > 0` was
    added to `TimeScale.SelfAdjoint.principal_solution_pos` while proving it.

12. **(4.23) rebuilt** from the proof of Theorem 4.46 and Corollaries 4.47, 4.50:
    `∫_{a₀}^{b₀} q Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)` (`TimeScale.SelfAdjoint.oscillatory_of_integral_ge`).

13. **Theorem 4.51.** (4.28) is stated as a lower bound for the lower limit of
    `∫_{t₁}^{t_k} q Δt` (allowing `+∞`). The book's proof that `z(t_k) → 0` treats only
    `z(t_k) ≥ 0` (`TimeScale.SelfAdjoint.oscillatory_of_seq_mu`).

14. **Definition 4.44** is formalized for `sup T = ∞`, the only case used (`TimeScale.SelfAdjoint.IsOscillatory`).

## §4.3

15. **The class `𝒜`.** `C¹_prd` functions are given with their derivative, via a finite
    partition into `C¹_rd` pieces (`TimeScale.SelfAdjoint.IsPiecewiseC1rd`, `TimeScale.SelfAdjoint.IsAdmissible`). The
    partition points are only required to be nondecreasing: a piece `[τ, τ]` of length zero says
    nothing about `u'`, so the class is the same, and the cut-off functions in the proof of
    Theorem 4.57 can use one fixed partition `a ≤ c ≤ σ(c) ≤ d ≤ σ(d) ≤ σ²(b)`.

16. **Theorem 4.56.** The cut-off function (`0` on `[a, c]`, `x` on `[σ(c), d]`, `0` on
    `[σ(d), σ²(b)]`) and the constants `C`, `D` were rebuilt from the proof
    (`TimeScale.SelfAdjoint.quadFunctional_cutoff`). The proof also covers `σ(c) = d` with `c < d`
    (`TimeScale.SelfAdjoint.quadFunctional_cutoff_aux`), which the proof of Theorem 4.57 needs: two consecutive
    right-scattered points `t₁ < σ(t₁)` with `x(t₁) = 0` and a sign change between `σ(t₁)` and
    `σ²(t₁)` give `c = t₁`, `d = σ(t₁)`, and the book's "`σ(c) < d`" cannot be arranged.

17. **Theorems 4.60, 4.61** are stated for both `ω = ∞` and `ω < ∞` with `ρ(ω) = ω`, limits
    along `T` (`TimeScale.SelfAdjoint.endFilter`).
    They also assume `a < ω` (`TimeScale.SelfAdjoint.BeforeEnd T a`), not only `a ∈ T`: for `a = ω < ∞` the
    interval `[a, ω)` is empty, and `∫_a^t Δs / γ₂(s) → 0` as `t → ω⁻`, so (4.29) fails for
    every choice of `γ₂` (`TimeScale.SelfAdjoint.trench_factorization`, `TimeScale.SelfAdjoint.exists_recessive`). The recessive
    solution is built as in the book's Theorem 4.61: if `∫_a^ω Δs / (p u u^σ) = L < ∞`, it is
    `u (L - ∫_a^t Δs / (p u u^σ))`, obtained as a global solution `L u - w` with `w(a) = 0`,
    `{u; w} = 1`; Trench's factorization is Pólya's factorization with the recessive solution.

29. **Theorem 4.53, converse.** "A positive solution on a subinterval `I` gives disconjugacy on
    `I`" needs the left end `c` of `I = [c, d]` to be a point of `T` (`TimeScale.SelfAdjoint.disconjugate_of_pos`):
    a generalized zero at `t > c` may come from a sign change between `ρ(t) < c` and `t`, where
    the positive solution is not controlled. For Exercise 4.58 the solution `x = 1` is positive on
    all of `T` and no such hypothesis is needed (`TimeScale.SelfAdjoint.disconjugate_q_zero`).

30. **Theorem 4.64 (Leighton–Wintner)** is proved without recessive solutions: if `x > 0` on
    `[t₀, ∞)`, the Riccati inequality gives `x^Δ < 0` on some `[T₁, ∞)`; at a minimum `m ≥ T₁` of
    `Q(t) = ∫_a^t q`, the function `p x^Δ + (∫_m^t q) x` is nonincreasing, so
    `x(t) ≤ x(m) + p(m) x^Δ(m) ∫_m^t Δs/p → -∞` (`TimeScale.SelfAdjoint.leighton_wintner`).

31. **Theorem 4.57 (Jacobi's condition).** In the converse direction, the cut-off function of
    Theorem 4.56 is admissible only after changing `u^Δ(c)` to `x^Δ(c)` when `μ(c) = 0` (the
    forward quotient `0/0 = 0` would not match the piece `x` at `c`); this changes `ℱ(u)` by
    nothing, since the right-dense point `c` has `Δ`-measure `0`. In the direct direction the
    book extends the Riccati solution `z` to `[a, σ²(b)]` "by making appropriate definitions";
    instead, the last step `[σ(b), σ²(b))` is computed directly:
    `z(σ(b)) u²(σ(b)) + μ(σ(b)) p(σ(b)) (u^Δ(σ(b)))² = u²(σ(b)) (p + μz)(σ(b)) / μ(σ(b)) ≥ 0`.
    The equality case uses that an rd-continuous function vanishing `Δ`-almost everywhere
    vanishes on `T`, and that `(u/x)^Δ = 0` on each piece, instead of Theorem 2.71
    (`TimeScale.SelfAdjoint.posDefOn_of_pos_solution`, `TimeScale.SelfAdjoint.disconjugate_of_posDefOn`).

## §4.4

18. **Boundary value problems** are posed for solutions on `[a, b]` (`TimeScale.SelfAdjoint.IsSolutionOn`,
    with `b ∈ T^{κ²}`); uniqueness is on `[a, σ²(b)]`.

19. **Theorem 4.73, symmetry.** The text extract reads `G(t, σ(s)) = G(σ(s), t)`, which fails on
    `T = ℤ`; (4.39) gives `G(σ(t), s) = G(σ(s), t)` (`TimeScale.SelfAdjoint.green_symm`).

20. **Theorem 4.80.** `G(t, s) < 0` fails when `σ(s) = σ²(b)` (e.g. `T = {0, 1} ∪ [2, 3]`,
    `a = 0`, `b = 2`, `s = 1`, `x^ΔΔ = 0`: `G(1, 1) = 0` by Corollary 4.76). We prove `G ≤ 0` on
    `[a, σ²(b)] × [a, b]` and `G < 0` under the extra hypothesis `σ(s) < σ²(b)`
    (`TimeScale.SelfAdjoint.greenFun_conjugate_neg`). The theorem also needs `a < σ²(b)` (found while proving
    it): for `a = σ²(b)` the equation is vacuously disconjugate on `[a, a]`, but the conjugate
    problem `x(a) = x(σ²(b)) = 0` has the nontrivial solution with `x(a) = 0`, `x^Δ(a) = 1`.
    Theorem 4.81 holds without it (for `a = σ²(b)` it only says `u(a) ≥ v(a)`).

21. **Theorem 4.81 and Corollary 4.86**: inequalities as in the text extract of Corollary 4.86
    (`Lu ≤ Lv`, `u ≥ v` at the boundary ⇒ `u ≥ v`). **Definition 4.85**: a generalized zero of
    `x^Δ` is `x^Δ(t) = 0` or a sign change of `x^Δ` between `ρ(t)` and `t`; the second zero
    `t₂ ∈ [a, σ(b)]` follows the first (`t₁ ≤ t₂`). The book omits the proof of Corollary 4.86.
    Our proof: the solution `ψ` with `ψ(σ(b)) = 1`, `ψ^Δ(σ(b)) = 0` has no generalized zero in
    `[a, σ²(b)]` (a zero `t₁ ≤ σ(b)` is followed by the zero `σ(b)` of `ψ^Δ`; at `σ²(b)` we have
    `ψ(σ²(b)) = ψ(σ(b)) = 1`), hence `ψ > 0` there; the solution `φ` with `φ(a) = 0`,
    `φ^Δ(a) = 1` satisfies `φ/ψ = p(a) ψ(a) ∫_a^t Δs / (p ψ ψ^σ) > 0` on `(a, σ²(b)]`, and
    `φ^Δ(σ(b)) > 0` because `p W(φ, ψ)` is constant. Green's function (4.39) built from `φ`, `ψ`
    is then `≤ 0`, and the proof of Theorem 4.81 applies.

32. **Green's functions (Definition before Theorem 4.70).** The book's `x(t) = ∫_a^{σ(b)}
    G(t, s) h(s) Δs` is a function on `[a, σ²(b)]`. Read as a function on all of `T`, it is in
    general not a solution near the end points: for `T = ℝ` it solves `Lx = 0` for `t > b`, so
    `(p x')'` jumps by `h(b)` at `b`. `TimeScale.SelfAdjoint.IsGreenFunction` therefore asks that `x` agree on
    `[a, σ²(b)]` with a solution of `Lx = h` on `T` satisfying the boundary conditions (the
    scaffold asked that `x` itself solve `Lx = h` on `[a, b]`, which is false). The proof of
    Theorem 4.70 avoids differentiating under the integral: with the fundamental system `u`, `v`
    at `a`, `U(·, s) = U(a, s) u + U^Δ(a, s) v`, where Cramer's rule expresses `U(a, s)`,
    `U^Δ(a, s)` through `u(σ(s))`, `v(σ(s))`, and `x` is `u ∫ ⋯ + v ∫ ⋯` plus the variation of
    constants solution. Exercise 4.72 is stated without the boundary conditions, which do not
    enter it.

22. **Periodic problems (Theorems 4.88, 4.89)** are stated with `a = 0`: the book's boundary
    points `a + σ²(T)`, `a + σ(T)` and the integral over `[a, σ(T))` agree only for `a = 0`
    (`TimeScale.SelfAdjoint.periodic_existsUnique`, `TimeScale.SelfAdjoint.isGreenFunction_periodic`).

## §4.5

23. **Problem (4.51)** was rebuilt as `x^ΔΔ + q x^σ + λx^σ = 0`,
    `R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a)) = 0`, `R_b(x) = γx(b) + δx^Δ(b) = 0`, which matches
    `A(λ) = x(b, λ){γ + δ x^Δ(b, λ)/x(b, λ)}` and the count in Theorem 4.105. (4.53) rebuilt as
    `β - αμ(ρ(a)) > 0` if nonzero, `α = -1` otherwise; `δ > 0` if nonzero, `γ = 1` otherwise
    (`TimeScale.SelfAdjoint.SLProblem`).

24. **(4.55)** is lost; from its use it makes `x(t, λ)` differentiable in `λ`. It is not needed
    as an assumption: differentiability in `λ` is proved from variation of constants and a
    Lipschitz bound (`TimeScale.SelfAdjoint.SLProblem.sol_lipschitz`, `TimeScale.SelfAdjoint.SLProblem.hasDerivAt_sol`).

25. **`n(λ)`** counts generalized zeros in the open interval `(a, b)`, as the book says: zeros
    `t` with `a < t < b`, and sign changes between `ρ(t)` and `t` with `a < t ≤ b`
    (`TimeScale.SelfAdjoint.SLProblem.zeroCount`). (An earlier version used `(ρ(a), b)`, following Example 4.110's
    "`(0, N)`". That reading is right only when `β ≥ 0` and `β ≠ αμ(ρ(a))`: for `β < 0` the sign
    change between `ρ(a)` and `a` is there for every `λ`, and when `β = αμ(ρ(a))` we have
    `x(a, λ) = 0` for every `λ`. Theorems 4.100 and 4.103 need `(a, b)`.)

33. **Theorem 4.100 has an exception.** If `β = αμ(ρ(a))`, `δ = 0` and `σ(a) = b`, then
    `A(λ) = x(b, λ) = μ(a) > 0` for every `λ`, so `A(λ) → ∞` fails (e.g. `T = ℤ`, `a = 1`,
    `b = 2`, `α = β = -1`). `TimeScale.SelfAdjoint.SLProblem.charFun_atBot` assumes we are not in this case and
    `TimeScale.SelfAdjoint.SLProblem.charFun_eq_mu` covers it; `charFun_pos_atBot` (`A(λ) > 0` for `λ` near `-∞`)
    holds in all cases.

34. **Lemma 4.99 (vi).** The book's proof takes `κ = min x²(·, λ*)` on a set where it can be
    `0` (e.g. when `β = 0`). Theorem 4.100 is proved directly instead: for all sufficiently
    negative `ν` there is a point `t₂` with `x(·, ν) ≥ 0`, `x^Δ(·, ν) ≥ 0` from `t₂` on and no
    generalized zeros in `(a, t₂]` (cases: the exceptional case, `ρ(a) < a`, `a` right-dense with
    `α ≤ 0`, and `a` right-dense with `α > 0`); then Lemma 4.99 (iv) gives the growth. Lemma
    4.99 (vi) follows from Theorem 4.100.

35. **Lemma 4.97** (Exercise 4.98) is proved by induction along `[a, b]`: for every `s`, and all
    `ν` near `λ`, `x(·, ν)` has at most as many generalized zeros in `(a, s]` (a zero at `s`
    counted) as `x(·, λ)`, and one fewer if `x(s, λ) = 0` and `x(·, ν)` has not yet crossed zero
    at `s`. The tools are uniform convergence of `x(·, ν)` and `x^Δ(·, ν)` on `[ρ(a), b]`
    and strict monotonicity near zeros.

36. **(4.54) gives `σ(ρ(a)) = a`**, used throughout (`TimeScale.SelfAdjoint.SLProblem.sigma_rho_a`).

26. **Theorem 4.102**: the boundary term `𝒯 = X x† W(X, x) + W(x̂, y)` was rebuilt from the proof.
    The integrand `(x x^σ)† W²(X, x)` jumps where `x` vanishes, and the book does not say why it
    can be integrated. `TimeScale.SelfAdjoint.SLProblem.extended_picone` assumes it agrees with an rd-continuous
    function on `[ρ(a), b)`. `TimeScale.SelfAdjoint.SLProblem.extended_picone_le` needs no such assumption: if
    `W(X, x) = 0` at the nodes of `x` (the points `t` with `x(t) x(σ(t)) < 0`), the integrand
    is `≥ 0` and the identity becomes `-⟨L(y) + λy^σ, y^σ⟩ ≥ ∑ β_ν² (λ - ρ_ν) + 𝒯(b) - 𝒯(ρ(a))`.
    This is all that the proofs of Theorems 4.103–4.108 use (they choose `β_ν` so that
    `W(X, x) = 0` at the nodes).

37. **Theorem 4.101** is stated at `t ∈ T^{κ²}` (the book: `t ∈ [ρ(a), ρ(b)]`). This contains
    `[ρ(a), b)`, which is all that Theorem 4.102 uses. At `t = b = ρ(b)` the second
    derivatives need not exist. The book's L'Hôpital step at a right-dense common zero
    writes `W(y, x)(t)` where `W(y, x)^Δ(t)` is meant; both are `0` there.

27. **Eigenvalue numbering.** `λ_{k+1}` is "the eigenvalue with exactly `k` eigenvalues below it"
    (`TimeScale.SelfAdjoint.SLProblem.IsKthEigenvalue`); Theorem 4.103 is stated as
    `n(λ) = #{λ* eigenvalue of (4.52) : λ* < λ}`.

38. **Theorem 4.103** is proved without the matrix `Z*`. A twin of the induction in Lemma 4.97
    shows that `n` is constant near every `λ` with `x(b, λ) ≠ 0`, and that at a zero `λ` of
    `x(b, ·)` it is constant on the left and one larger on the right (Theorem 4.96 gives the
    sign of `x(b, ν) x^Δ(b, λ)` as the sign of `ν - λ`). The number of eigenvalues of (4.52)
    below `λ` jumps in the same way, and both are `0` for very negative `λ` (Theorem 4.100), so
    they agree everywhere (a real induction, `TimeScale.SelfAdjoint.SLProblem.eq_of_local`). The invertibility
    of `Z*` is used, and proved, only inside `TimeScale.SelfAdjoint.SLProblem.picone_bound` (Theorems 4.104 and
    4.108). There its rows are the zeros and nodes of `x(·, λ)` in `(a, b)`. The book also
    imposes conditions at `ρ(a)`, `a` and `b`; the boundary conditions make those hold
    automatically.

39. **The remark after Theorem 4.103** (`λ₁ ≤ λ*₁`, `λ*_k < λ_{k+1}` via `sgn A(λ_{k+1})`) is
    replaced by an exact interlacing statement for `δ ≠ 0`
    (`TimeScale.SelfAdjoint.SLProblem.eigCount_eq_add_jump`):
    `#{λ_k < λ} = #{λ*_k < λ} + j(λ)`, where `j(λ) = 1` if `x(b, λ) = 0` or
    `A(λ) x(b, λ) < 0`, and `j(λ) = 0` otherwise. So `λ₁ < λ*₁ < λ₂ < λ*₂ < ⋯`. For `δ = 0` the
    two problems coincide. Theorem 4.107 follows, and for `δ = 0` it holds with `λ_k = λ*_k`.

40. **Theorem 4.106.** The book proves `n(λ_{k+1}) ≥ k` with Theorem 4.102 "as in Theorem 4.103".
    Here it follows from Theorem 4.103 and the interlacing (note 39): at an eigenvalue of (4.51),
    the two counts agree.

41. **Theorem 4.104.** The book's proof takes `λ ∈ (λ*_k, λ*_{k+1}]`, which presupposes that
    `λ*_{k+1}` exists. The formal proof shows `λ ≤ R(y)` for every `λ` with exactly `k`
    eigenvalues of (4.52) below it. Since these `λ` are bounded by `R(y)`, a `(k+1)`-st eigenvalue
    exists. The admissible `y` satisfy `R_a(y) = 0` and `y(b) = 0` (the book writes
    `y(ρ(a)) R_a(y) = y(b) R_b(y) = 0`, which is garbled in the extract).

42. **Theorem 4.108** is proved the same way, with the boundary conditions at `b` from
    `(γ, δ)`. The minimum is attained at `x_{k+1}` because `R(x_{k+1}) = λ_{k+1}`.

43. **Theorem 4.105** is stated without a proof that survives in the extract (the blueprint
    sketch mentions a polynomial recursion in `λ` for finite `[a, b]`). The formal proof
    (`TimeScales/SelfAdjoint/Eigenvalue/Count.lean`) works for finite and infinite `[a, b]` alike. It first counts
    the eigenvalues of the Dirichlet problem (4.52): `|E| + 1 + def(β - αμ(ρ(a))) = |[a, b]|`.
    The upper bound comes from Theorem 4.103: an eigenfunction for `λ*_{k+1}` has `k`
    generalized zeros in `(a, b)`, and none at `σ(a)` when `β = αμ(ρ(a))`.

44. **Test functions for Theorem 4.105.** The lower bound applies Theorem 4.104 to combinations
    of `x(·, 0)` (only when `β ≠ αμ(ρ(a))`) and functions `Y_p` with `L(Y_p) = ℓ_p` and
    `Y_p = Y_p^Δ = 0` at `ρ(a)`, where `ℓ_p` are the Lagrange basis polynomials of finitely many
    points `p` of `[ρ(a), b)` with `σ(p) < b` or `σ(p) = p`. A combination with `y^σ = 0` on
    `[ρ(a), b)` has all coefficients `0`, so enough independent test functions exist.

45. **Theorem 4.105 for `δ ≠ 0`.** Above all eigenvalues the interlacing gives
    `|F| = |E| + j(λ)` with `j(λ) ∈ {0, 1}`. To rule out `j(λ) = 0`, `picone_bound` was
    generalized to allow `x(b, λ) ≠ 0` with `x(b, λ)A(λ)δ ≥ 0`, so that every large `λ` would be
    at most `R(y)` for a fixed admissible `y`. The point `ρ(b)` may then be used too, because
    `R_b(y) = 0` and `y(b) = 0` give `y^Δ(b) = 0`. For infinite `[a, b]`, `|F| ≥ |E| = ∞`
    by the interlacing.

## Not formalized

Numerical examples and computational exercises: Examples 4.6–4.8, 4.13–4.15, 4.37, 4.38, 4.48,
4.49, 4.52, 4.62, 4.77, 4.90, 4.109, 4.110 and Exercises 4.3, 4.4, 4.9, 4.16, 4.18, 4.25,
4.39–4.41, 4.63, 4.65, 4.66, 4.78, 4.79, 4.91, 4.98 (Exercise 4.98 is Lemma 4.97, which is
formalized). Exercise 4.10 and Example 4.11 (item 5).
