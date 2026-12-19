# The $\sigma$ Continuum, Yang–Mills, and $W_0$–$W_6$

**Top-down logical direction:** Everything in `lean-foundation` begins at the zero-axiom minimal generator $\sigma : A \mapsto AB,\; B \mapsto A$ (`Foundation.lean`) and its algebraic invariants ($\mathbb{Z}[\varphi]$, missing $4 = 3 + 1$, $S^3$ double cover $2I \leftrightarrow \widetilde{E}_8$). Euclidean $\mathbb{R}^4$ ($E(4) = \mathbb{R}^4 \rtimes SO(4)$, palindrome reflection $E_0$–$E_4$), Minkowski $\mathbb{R}^{3,1}$ (hyperbolic eigenvalue pair $(\varphi, -\psi)$, Poincaré covariance $W_0$–$W_6$), and the 4D non-abelian Wilson lattice are dual spacetime projections ("residue" shadows) forced by $\sigma$, not separate starting assumptions.

**A tower is the local object at a point. The candidate field theory is the homogenized continuum whole.** A single finite-dimensional tower (`sigmaContinuumOSPackage`) has an exact spectral gap $\Delta_\sigma(g)$ but cannot carry opposite relativistic boosts (`no_opposite_boosts`). The joint Lean entry point is `PhysicsTree.Gauge.sigma_continuum_wightman_facts` ([`SigmaContinuumWightman.lean`](../PhysicsTree/Gauge/SigmaContinuumWightman.lean)), which bundles:

1. **Proved for the local tower:** core counts (`sigma_shell_binding`), completed Hilbert space, self-adjoint Hamiltonian, and exact gap $\Delta_\sigma(g)$.
2. **Proved for homogenized shell and gauge-covariant dynamics:** exact 9-point affine $\widetilde{E}_8$ McKay spectral gap $\psi^2/2$ ([`SigmaMcKaySpectralGap`](../PhysicsTree/Gauge/SigmaMcKaySpectralGap.lean)), coupled $U(d)$ ensembles ([`SigmaHomogenizedDynamics`](../PhysicsTree/Gauge/SigmaHomogenizedDynamics.lean)), relativistic dispersion $\omega_k(\mathbf{p}) = \sqrt{\|\mathbf{p}\|^2 + M_k^2}$ resolving `no_opposite_boosts` ([`SigmaRelativisticDispersion`](../PhysicsTree/Gauge/SigmaRelativisticDispersion.lean)), and reflection-positive asymptotically-free Källén–Lehmann kernel $G_{\mathrm{KL}}$ ([`SigmaKallenLehmannAF`](../PhysicsTree/Gauge/SigmaKallenLehmannAF.lean)).
3. **Proved for genuine 4D continuum & lattice Yang–Mills (`yang_mills_master_closure`):** all 7 pillars of [`YangMillsMasterClosure.lean`](../PhysicsTree/Gauge/YangMillsMasterClosure.lean) summarized in Section 6 below.
4. **Open Clay Millennium Frontier:** constructing an inhabitant of `TrueYMContinuumClayFrontier` (or `QuarticDressedFrontierExtension`) for compact simple non-abelian gauge group $G$ (Section 7).

---

## 1. What the external problem asks

Jaffe and Witten, [*Quantum Yang–Mills Theory*, §4, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6):

> Prove that for any compact simple gauge group $G$, a non-trivial quantum Yang–Mills theory exists on $\mathbb{R}^4$ and has a mass gap $\Delta > 0$. Existence includes establishing axiomatic properties at least as strong as those cited in [45, 35].

Read alongside [§3, p. 5](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5) and footnote 1, for **each** compact simple $G$, the **same theory** must supply:

- A positive Hilbert space with a strongly continuous unitary Poincaré action (or appropriate cover), a unique invariant unit vacuum up to phase, and commuting self-adjoint translation generators $(H, \mathbf{P})$ with joint spectrum in the closed forward cone ($H\Omega = 0$).
- Covariant local fields as operator-valued distributions on a common invariant dense domain, with the vacuum cyclic for the field algebra and gauge-invariant bosonic observables commuting at spacelike separation.
- Renormalized local operators corresponding to gauge-invariant polynomials in $F = dA + A \wedge A$ and its covariant derivatives (e.g. $\operatorname{Tr}(F_{ij} F_{kl})$), matching the short-distance asymptotics of perturbative Yang–Mills.
- A nontrivial excitation sector with strict mass gap:

$$
\operatorname{spec} H \subseteq \{0\} \cup [\Delta, \infty), \qquad 0 < \Delta \le m = \sup\{d > 0 : \operatorname{spec} H \cap (0, d) = \varnothing\} < \infty.
$$

A Wilson lattice limit is one possible constructive route (**Route A**), not a required starting point; a direct continuum construction (**Route B**) satisfying OS or Wightman axioms is equally valid.

---

## 2. From distinction to the arithmetic shell

[`sigma_shell_binding`](../PhysicsTree/Core/SigmaShellBinding.lean) is a zero-kernel-axiom theorem uniting `Distinction`, `Sigma`, `Closure`, `Hierarchy`, `IcosianShell`, and `McKay`. Among the 16 binary $2 \times 2$ matrices under unimodularity, irreducibility, and growth, the unique normalized surviving rule is $\sigma : A \mapsto AB,\; B \mapsto A$, whose unique finite fixed word is `[]` and whose orbits have Fibonacci length $|w_n| = F_{n+2}$.

Writing $e = L_{L_3} = L_4 = 7$, $r = F_e = 13$, and $s = r - 1 = 12$ gives:

$$
L_3 = F_4 + F_2 = 3 + 1, \qquad F_{12} = s^2 = 144, \qquad N_{\mathrm{hier}} = er = 91, \qquad N_{\mathrm{CC}} = e^2 s = 588.
$$

The spin cover count is $|2I| = 2 \cdot 12 \cdot 5 = 120$. For the nine affine $\widetilde{E}_8$ nodes with Kac marks $d = (1, 2, 3, 4, 5, 6, 4, 2, 3)$, Lean proves:

$$
C_{\widetilde{E}_8} d = 0, \qquad \sum_i d_i^2 = 120, \qquad \sum_i d_i = 30, \qquad 8(30 + 1) = 248.
$$

On any cycle of length $n \ge 4$ with $H_{\mathrm{cyc}} = T + \operatorname{diag}(V)$ and $V_i^3 = V_i$, [`DiscreteQM`](../PhysicsTree/Analytic/DiscreteQM.lean) proves $T_3 = \operatorname{Tr}(H_{\mathrm{cyc}}^3) = 7 \sum_i V_i$, yielding (`trace_bindings`):

$$
r T_3 = N_{\mathrm{hier}} \sum_i V_i, \qquad s T_3^2 = N_{\mathrm{CC}} \Bigl(\sum_i V_i\Bigr)^2.
$$

Independently, the analytic Hopf integral on $S^3$ equals $pq$, reproducing $91$ at $(7, 13)$ and $588$ at $(49, 12)$.

---

## 3. The local tower theorem

For `g : CartanFamily` with `hg : isValidCompactSimple g`, set:

$$
\varphi = \frac{1 + \sqrt{5}}{2}, \quad \psi = -\varphi^{-1}, \quad \delta = -\log(\psi^2) = 2\log\varphi, \quad b_0(g) = \tfrac{11}{3} h^\vee(g), \quad \Delta_\sigma(g) = b_0(g)\delta, \quad M_k = \varphi^k \Delta_\sigma(g).
$$

At cutoff $N$, `SigmaObsSpace N` consists of $(c, a_0, \ldots, a_N)$ with OS pairing $\bar{c} c' + \sum_k \bar{a}_k a'_k$, vacuum $(1, 0)$, and contractive shift $T_t(c, a) = (c, (e^{-t M_k} a_k)_k)$. The [tower Hamiltonian proof](../PhysicsTree/Gauge/SigmaTowerHamiltonian.lean) establishes exact completion dimension $N + 2$, self-adjointness of $H_N = \operatorname{diag}(0, M_0, \ldots, M_N)$, exact Dirichlet energy identity:

$$
\sup_{t > 0} \frac{\|x\|^2 - \operatorname{Re}\langle x, T_t x\rangle}{t} = \sum_k M_k |a_k|^2 = \langle x, H_N x\rangle,
$$

exact spectrum $\{0, M_0, \ldots, M_N\}$ with greatest gap $\Delta_\sigma(g)$ (`greatest_gap`), and exact shift Gram positivity (`time_gram`):

$$
\sum_{i,j} \langle x_i, T_{t_i + t_j} x_j\rangle = \left\|\sum_i T_{t_i} x_i\right\|^2 \ge 0.
$$

With structural anchors $A = \varphi^{91}$ and $C_\sigma = \varphi^{-588}$ satisfying $C_\sigma A^7 = \varphi^{49}$, every shell satisfies (`anchor_shifts`, `cc_transfer`, `cc_first_mode`):

$$
M_{k+91} = A M_k, \qquad C_\sigma M_{k+588} = M_k, \qquad C_\sigma = (\psi^2)^{294} = \exp\!\left[-\frac{294}{b_0(g)} \Delta_\sigma(g)\right] = \langle e_0, T_{294/b_0(g)} e_0\rangle.
$$

---

## 4. Homogenized shell, gauge-covariant, and relativistic dynamics

- **Affine $\widetilde{E}_8$ McKay spectrum & lazy equilibration ([`SigmaMcKaySpectralGap`](../PhysicsTree/Gauge/SigmaMcKaySpectralGap.lean)):** Verifies the full 9-point spectrum $\operatorname{spec}(P) = \{1, \pm\frac{\varphi}{2}, \pm\frac{1}{2}, \pm\frac{\varphi-1}{2}, 0, -1\}$, raw period-2 bipartite oscillation on `eigenVec 8`, sharp golden Poincaré gap $\mathcal{E}_{\widetilde{E}_8}(f) \ge \frac{\psi^2}{2}\operatorname{Var}_\pi(f)$, and lazy equilibration $\operatorname{Var}_\pi(P_{\mathrm{lazy}}^n f) \le (1 - \psi^2/4)^{2n} \operatorname{Var}_\pi(f) \to 0$.
- **Coupled $U(d)$ gauge-covariant ensembles ([`SigmaHomogenizedDynamics`](../PhysicsTree/Gauge/SigmaHomogenizedDynamics.lean)):** On weighted site ensembles `GaugeEnsemble V d` with $H_{\mathrm{hom}}(U) = H_{\mathrm{loc}} + K_U$, proves exact $U(d)$ gauge covariance, uniform gap $\Delta_\sigma(g)$, pointwise decay bound $\operatorname{Re}\langle(0, \tilde{\psi}), T_t(U)(0, \tilde{\psi})\rangle \le e^{-t\Delta_\sigma(g)}\|(0, \tilde{\psi})\|^2$, pure-gauge zero modes, and frustrated-plaquette diamagnetic lift $\ge \frac{1}{4}\|\tilde{\psi}\|^2$.
- **Relativistic continuum dispersion ([`SigmaRelativisticDispersion`](../PhysicsTree/Gauge/SigmaRelativisticDispersion.lean)):** Homogenizes the radial ladder over $\mathbf{p} \in \mathbb{R}^3$ with $\omega_k(\mathbf{p}) = \sqrt{\|\mathbf{p}\|^2 + M_k^2}$, restoring the exact opposite-boost identity:

$$
B_\beta H B_\beta^{-1} + B_{-\beta} H B_{-\beta}^{-1} = (2\gamma) H,
$$

which directly resolves the finite-dimensional obstruction `no_opposite_boosts` and fills the continuous spectral ray $[\Delta_\sigma(g), \infty)$.
- **Conditional global transfer ([`SigmaHomogenization`](../PhysicsTree/Gauge/SigmaHomogenization.lean)):** If linear samples recover norms and control Euclidean time correlations $\int e^{-tE}\,d\mu_u(E) \le R_{s_n}(0, J_n u; t) + \epsilon_n(u, t)$ ($\epsilon_n \to 0$), then `Homogenization.finite_gap` proves $0 < \Delta_\sigma(g) \le m < \infty$ and `Homogenization.toWightman` constructs a `WightmanYangMillsMassGap g`.

---

## 5. $W_0$–$W_6$ on a single hierarchy & Källén–Lehmann resolution

[`Wightman.Satisfies D W`](../PhysicsTree/Gauge/WightmanDistributions.lean) formalizes the distribution-level axioms (Brennecke §5): normalization & temperedness ($W_0$), Poincaré covariance ($W_1$), forward-cone momentum spectrum ($W_2$), Hermiticity ($W_3$), multi-degree Borchers positivity ($W_4$), spacelike microcausality ($W_5$), and spacelike clustering ($W_6$).

For the spliced local profile $G(r)$, [`SigmaTowerFieldTests`](../PhysicsTree/Gauge/SigmaTowerFieldTests.lean) proves `no_W4_sample_squares`, `reflected_difference_neg` ($G(2s) - 2G(s+t) + G(2t) < 0$ at $s = 1/4, t = 23/32$), and `no_reflected_limit`. [`SigmaKallenLehmannAF`](../PhysicsTree/Gauge/SigmaKallenLehmannAF.lean) proves this defect is an artifact of the splice at $r = 1$: since $e < 13/4 < \Delta_\sigma(g)$, the smooth positive spectral density $\rho_{\mathrm{AF}}(g, E) = \frac{b_0(g)}{5040}\frac{E^7}{(\log E)^2}$ defines:

$$
G_{\mathrm{KL}}(g, r) = \int_{\Delta_\sigma(g)}^\infty e^{-rE}\,\rho_{\mathrm{AF}}(g, E)\,dE \qquad (r > 0),
$$

which unconditionally satisfies $G_{\mathrm{KL}} > 0$, exact `OS2` time-reflection positivity for all finite combinations at $t_i > 0$, exponential decay at rate $\Delta_\sigma(g)$, and the exact short-distance limit:

$$
\lim_{r \to 0^+} r^8 (\log(1/r))^2 G_{\mathrm{KL}}(g, r) = b_0(g).
$$

---

## 6. Proved 4D Non-Abelian Yang–Mills, OS Hierarchy, Wightman Reconstruction & Master Closure

All 13 modules below compile unconditionally with `0 sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only (see [`ROADMAP.md`](../ROADMAP.md) for full theorem-by-theorem listings):

| Module | Headline Theorems | What Is Proved Unconditionally |
|---|---|---|
| [`YangMills4DLatticeOS.lean`](../PhysicsTree/Gauge/YangMills4DLatticeOS.lean) | `ymExpectation4D_gauge_invariant`, `ymLatticeSiteCorr_translate_invariant`, `ym4D_os2_reflection_positive`, `LatticeYMHilbert` | Exact 4D local gauge invariance, `OS1_lat` translations, all-degree `OS2_4D` Osterwalder–Seiler reflection positivity, and finite-volume OS Hilbert space on $(\mathbb{Z}/2M\mathbb{Z})^4$ for every compact group $D$ and $\beta \in \mathbb{R}$. |
| [`YangMillsEuclideanHierarchy.lean`](../PhysicsTree/Gauge/YangMillsEuclideanHierarchy.lean) | `SatisfiesOS`, `not_isGaussian4_of_isInteracting4`, `subsequential_limit_preserves_os`, `YM4DContinuumFrontier` | Full $n$-point continuum OS hierarchy ($E_0, E_0', E_1, E_2, E_3, E_4$), centered 4-point Ursell cumulant ($U_4 \neq 0 \implies \neg\mathrm{IsGaussian4}$), Borchers OS reconstruction, and Seiler limit preservation. |
| [`YangMills4DUVIRBridge.lean`](../PhysicsTree/Gauge/YangMills4DUVIRBridge.lean) | `wilsonLoop_npoint_uniform_bound`, `spectral_subsequential_limit_preserves_E0_E1_E2_E3`, `ym4D_strong_coupling_dobrushin_gap` | Uniform closed-loop bounds $\|\langle\prod W_{\gamma_i}\rangle\| \le 1$, continuous $E(4)$ + asymptotic `OS2` ($\varepsilon_m \to 0$) recovery, volume-independent 4D strong-coupling Dobrushin gap $-\log(36\beta) > 0$ ($0 < \beta < 1/36$), and Dobrushin/RG Borchers reconstruction. |
| [`OSAnalyticContinuation.lean`](../PhysicsTree/Gauge/OSAnalyticContinuation.lean) | `klAFWick_differentiableOn`, `klAFWightmanDist_W2`, `tubeWickMulti_differentiableOn_coord`, `temperedSpectralDist_W2` | Right-half-plane & multivariable forward-tube holomorphicity, $\tau \to 0^+$ Minkowski boundary limits, `HasTemperateGrowth` for `klAFMeasure`, and exact $n$-point `W2` forward-cone support. |
| [`WightmanReconstruction.lean`](../PhysicsTree/Gauge/WightmanReconstruction.lean) | `wightman_wordGram`, `poincareRep`, `fieldOp_microcausal`, `wightmanVacuum_unique` | Complete Streater–Wightman Reconstruction Theorem from $W_0$–$W_6$: `WightmanHilbert`, unit vacuum, unitary Poincaré action, dense invariant domain, covariant Hermitian microcausal fields, and vacuum uniqueness. |
| [`YangMills4DNonAbelianEdge.lean`](../PhysicsTree/Gauge/YangMills4DNonAbelianEdge.lean) | `ym4D_polyakov_loop_vanishes_all_couplings`, `ym4D_su2_plaquette_ursell4_neg_near_zero`, `ym4D_large_field_peierls_bound_unconditional`, `freeEnergyDensity4D_uniform_balaban_bounds` | Exact 4D $\mathbb{Z}_N$ center symmetry ($\langle P_L\rangle = 0$ at all $\beta$), exact $\mathrm{SU}(2)$ 4D plaquette $U_4(0) = -1/16 < 0$ persisting to $|\beta| < \beta_0$, Peierls large-field suppression, and volume-uniform Balaban free-energy bounds, convexity & action monotonicity. |
| [`RouteAgnosticClayFrontier.lean`](../PhysicsTree/Gauge/RouteAgnosticClayFrontier.lean) | `ContinuumClayFrontier`, `WightmanHasMassGap`, `vacFamily_satisfiesOS`, `klAFGaussianWightman_benchmark`, `topDown_missing_piece_theorem` | Route-agnostic target decoupling Clay §4 from lattice vs. continuum routes (`ofLatticeFrontier`, `ofTopDownSpectralLimit`), non-vacuity benchmark `vacFamily`, 4D Euclidean & Minkowski AF Gaussian benchmarks ($W_0$–$W_3$, $\Delta_\sigma(g)$, $U_4 = 0$), and proof that no Gaussian field can inhabit the frontier. |
| [`ContinuumCompositeNonGaussian4D.lean`](../PhysicsTree/Gauge/ContinuumCompositeNonGaussian4D.lean) | `compositeSqWightman_master`, `compositeSqWightman_obstructs_negative_quartic`, `ymCurvature_gauge_covariant`, `ymActionDensity_gauge_invariant`, `ymBianchi_identity`, `TrueYMContinuumClayFrontier` | Breaks $U_4 = 0$ in continuum 4D Minkowski space via $:\!\phi^2\!:$ (`W0–W3`, doubled gap $2\Delta_\sigma(g)$, $\operatorname{Re}(U_4) > 0$, zero UV subtractions); proves exact $0 \le \operatorname{Re}(U_4)$ sign obstruction; proves 4D continuum non-abelian $SU(N)$ curvature covariance, $\operatorname{Tr}(F^2)$ invariance & Bianchi identity; sharpens frontier to `TrueYMContinuumClayFrontier` requiring same-field $\operatorname{Re}(U_4) < 0$. |
| [`YangMillsMasterClosure.lean`](../PhysicsTree/Gauge/YangMillsMasterClosure.lean) | `UnifiedSigmaYMArchitecture`, `yang_mills_master_closure`, `quarticDressedSchwinger4D_master`, `quarticDressedWightman4D_master`, `QuarticDressedFrontierExtension` | Unifies all 7 pillars with `TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction` + strict trichotomy (`¬ IsGaussian4`, $W \neq :\!\phi^2\!:$); builds 4D Euclidean (`E0, E1, E3`) and 4D Minkowski AF (`W0–W3`, $\Delta_\sigma(g)$) quartic-dressed hierarchies clearing $0 \le \operatorname{Re}(U_4)$ with same-field $\operatorname{Re}(U_4^{(\lambda)}) < 0$ at $n = 4$; isolates remaining UV-removal estimates in `QuarticDressedFrontierExtension`. |
| [`ConstructiveQFTResummation.lean`](../PhysicsTree/Gauge/ConstructiveQFTResummation.lean) | `nonPerturbativeQuarticField4D_master`, `polymer_cumulant_resummation_factorial_bound`, `quarticYMUrsell4_uniform_neg_on_Icc`, `subsequential_limit_preserves_W0_to_W5_and_massGap`, `PolymerResummedFrontierBridge`, `constructive_qft_resummation_master` | Proves all-order ($n \in \mathbb{N}$) 4D continuum `nonPerturbativeQuarticField4D` on smooth radial balls (`E0 + E0' + SO(4) + all-n E2 + all-n W4 + E3 + W3 + W5 + same-field Re(U₄) < 0`, IR-pinned); polymer tree-graph cumulant resummation ($u_k \le (k-1)!\, R^k \implies a_n \le n!\,(2R)^n \to E_0'$) & exponential-decay clustering; compact-window uniform negative $U_4$ ceilings; limit preservation of $W_0$–$W_5$, `WightmanHasMassGap`, and $\operatorname{Re}(U_4) \le -c < 0$; and upgraded bridge `PolymerResummedFrontierBridge → TrueYMContinuumClayFrontier`. |
| [`CellCoupledPolymer4D.lean`](../PhysicsTree/Gauge/CellCoupledPolymer4D.lean) | `massiveCellMatrix_coercive`, `cellCoupled_E0Prime`, `cellCoupled_E2_and_W4`, `cellCoupled_halfSpace_OS2_reflection_positive`, `cellCoupled_negative_quartic`, `cellCoupled_exponential_decay`, `cellCoupled_spatial_cluster_limit`, `CellRefinementContinuumLimit`, `cell_coupled_polymer_4d_master` | Bridges `nonPerturbativeQuarticField4D` and `quarticDressedWightman4D` via a finite spatial phase-cell coupled quartic Boltzmann measure with massive kernel $K_{\Delta,\Delta'}$ (`e^{-Δ_σ(g)‖z_Δ - z_{Δ'}‖}`): proves Gaussian-domination `E0` & `E0'`, exact all-$n$ mixed-degree `E2` & `W4`, `E3`, `W3`, `W5`, Hubbard–Stratonovich half-space `OS2` RP, strictly coupled same-field $\operatorname{Re}(U_4) < 0$ on $0 \le \kappa < \kappa_0$, exact uniform exponential decay $0 \le \langle X_0 X_1\rangle \le C(\lambda)\kappa e^{-\Delta_\sigma(g)\|z_0-z_1\|}$ feeding directly into `polymer_exponential_decay_implies_cluster_factorization`, and clean continuum cell-refinement interface `CellRefinementContinuumLimit → PolymerResummedFrontierBridge → TrueYMContinuumClayFrontier`. |
| [`ContinuumNonAbelianSpectral4D.lean`](../PhysicsTree/Gauge/ContinuumNonAbelianSpectral4D.lean) | `ymQuarticPotential_ad_invariant`, `ymQuarticPotential_o4_invariant`, `ymQuarticPotential_nonabelian_pos`, `su2_ymQuarticPotential_eq_cross_sq`, `commUrsell4_neg_from_nonabelian_commutator`, `ymRunningCoupling_pos_and_tendsto_zero`, `spectralModeYMWeight_o4_and_integrable`, `continuumCommutatorField4D_master`, `spectralWightman_W0_to_W3_and_massGap`, `PureContinuumSpectralYMLimit`, `continuum_nonabelian_spectral_4d_master` | **Pure-continuum zero-grid** 4D non-abelian $\mathrm{SU}(N)$ spectral module (NO spatial lattice / NO $a_m \to 0$): proves exact $\mathrm{SU}(N)$- & continuous $O(4)$-invariant Yang–Mills commutator potential $V_{\mathrm{YM}}(A) = -\frac{1}{4}\sum\operatorname{Re}\operatorname{Tr}([A_\mu, A_\nu]^2) \ge 0$ ($N=1$ zero, $N \ge 2$ positive, Pauli $(\mathbb{R}^3, \times) \cong \mathfrak{su}(2)$ cross-product formula); proves pure non-abelian commutator weight $e^{-(u^2+v^2)-\lambda u^2 v^2}$ (zero $x^4$ term) drives $U_4(\lambda)/\lambda \to -3/2 < 0$ and all-order smooth $SO(4)$ `continuumCommutatorField4D` (`E0+E0'+SO(4)+all-n E2/W4+E3/W3/W5+Re(U₄)<0`); proves asymptotically-free $g_{\mathrm{YM}}^2(\Lambda) \to 0^+$ & $O(4)$-invariant integrable `spectralModeYMWeight`; proves pure-continuum OS II `spectralWightman_W0_to_W3_and_massGap` automatically discharging `W0–W3` + `WightmanHasMassGap` inside zero-grid Route B `PureContinuumSpectralYMLimit → TrueYMContinuumClayFrontier`. |
| [`GoldenSpectralContinuumBridge.lean`](../PhysicsTree/Gauge/GoldenSpectralContinuumBridge.lean) | `kam_diophantine_shell_bound`, `golden_shell_cauchy_and_E0Prime`, `heat_kernel_rp_defect_superexp_vanishes`, `heatKernelAFKernel_os2_and_tendsto`, `golden_running_coupling_transmutation`, `brst_ward_defect_geometric_vanishing`, `golden_shell_uniform_clustering_and_E4`, `golden_shell_negative_quartic_persistence`, `GoldenSpectralContinuumBridge`, `golden_spectral_continuum_bridge_master` | Formalizes all five golden-ratio spectral-cutoff ($\Lambda_m = \Lambda_0 \varphi^m$) continuum-bridge lemmas: (1) KAM Diophantine small-divisor bound $\implies \varphi^{-\alpha k}$ Cauchy convergence in $\mathcal{S}'(\mathbb{R}^{4n})$, `E0`, `E0'` with constant $\max(C_0, A)(1 + (1 - \varphi^{-\alpha})^{-1})$, and exact polymer identity `schwingerFromCumulants ((k-1)! R^k) n = n! R^n`; (2) super-exponential heat-kernel RP defect decay $K_F e^{-c \Lambda_0^2 \tau^2 \varphi^{2m}} \to 0$, exact `OS2` heat-kernel AF regulator $G_{\Lambda_m}^{\mathrm{HK}} \to G_{\mathrm{KL}}$, and `E0+E1+E2+E3` recovery; (3) exact 1-loop dimensional-transmutation invariance $\Lambda_m e^{-1/(b_0 g_m^2)} = \Delta_\sigma(g)$ & BRST Ward defect vanishing `W_BRST m f → 0`; (4) uniform exponential clustering $C_{\mathrm{gap}} = C_0 + B_2/(1 - \varphi^{-\alpha}) \implies$ `E4`; and (5) non-cancellation $U_4^{(m)}.\mathrm{re} \le -c_{\mathrm{ren}} < 0 \implies$ `IsInteracting4`, promoting `GoldenSpectralContinuumBridge → PureContinuumSpectralYMLimit → TrueYMContinuumClayFrontier → WightmanReconstruction`. |

---

## 7. Hand-off pipeline, $n = 4$ nuance, and the remaining Clay Millennium frontier

The legacy repository proposition [`ClayFinalStatement`](./CLAY.md) is proved at $N = 0$ by `sigma_tower_closes_clay_final`, and `SigmaTower.same_witness` shows it does not enforce 4D local fields, Poincaré covariance, or positivity of the spliced profile. The external Jaffe–Witten §4 problem is instead captured by the sharpened, route-agnostic frontier `TrueYMContinuumClayFrontier` and its top-down hand-off pipeline:

$$
\mathrm{QuarticDressedFrontierExtension} \xrightarrow{\mathrm{toTrueYMFrontier}} \mathrm{TrueYMContinuumClayFrontier} \xrightarrow{\mathrm{toContinuumClayFrontier}} \mathrm{ContinuumClayFrontier} \xrightarrow{\mathrm{reconstructFullQFT}} \text{Wightman QFT } (\Delta > 0)
$$

- **Why `quarticDressedSchwinger4D` and `quarticDressedWightman4D` are first-order ($n = 4$) dressings:** both use `addAtFour` to dress the Gaussian base (`eucRegMeasure4D` or `klAFMeasure4D`) at degree $n = 4$ by the exact negative quartic cumulant `quarticYMUrsell4 lam < 0` coupled to a 4D momentum-conserving contact vertex, leaving $n = 2$ and $n \ge 6$ Gaussian. This proves $E_0, E_1, E_3$ / $W_0$–$W_3$, $\Delta_\sigma(g)$, and same-field $\operatorname{Re}(U_4^{(\lambda)}) < 0$ unconditionally while cleanly isolating the remaining all-order non-perturbative estimates.
- **Constructing an inhabitant of `TrueYMContinuumClayFrontier` for a compact simple non-abelian gauge group such as $\mathrm{SU}(2)$ or $\mathrm{SU}(3)$ remains the open Clay Millennium Problem:**
  - **Route B (Top-Down Continuum / Spectral-Action Path → `QuarticDressedFrontierExtension` → `TrueYMContinuumClayFrontier`):** does **not** require bottom-up lattice RG crossover. Its exact remaining obligations are all-order ($n \ge 6$) non-perturbative resummation of the nonlinear $[A_\mu, A_\nu]^2$ dynamics yielding: (1) uniform OS II factorial growth bounds `E0'`, (2) all-$n$ mixed-degree reflection / Borchers positivity (`E2`/`W4`, or vanishing continuum RP defect $\varepsilon_m \to 0$ as $\Lambda \to \infty$), (3) spacelike microcausality `W5` & clustering `E4`/`W6`, and (4) persistence of same-field $\operatorname{Re}(U_4) < 0$ and `WightmanHasMassGap` at $\Delta > 0$ as $\Lambda \to \infty$.
  - **Route A (Bottom-Up Wilson Lattice / Seiler Path → `YM4DContinuumFrontier` → `ContinuumClayFrontier`):** requires renormalized UV stability `E0'` for local composite fields as $(a, \beta) \to (0^+, \infty)$, global UV-to-IR RG crossover driving $\beta(a) = 2 b_0 \log(1/(a\Lambda_{\mathrm{YM}})) \to \infty$ into the IR Dobrushin ball $\gamma_{\mathrm{IR}} < 1$, and scaling-limit $SO(4)$ restoration with persistent $U_4 < 0$.
  - **Common analytic bridge (OS II converse):** `OSAnalyticContinuation.lean` proves forward-tube holomorphicity, Minkowski boundary convergence, and exact `W2` from positive-energy spectral measures; deriving the full $W_0$–$W_6$ hierarchy (including Bargmann–Hall–Wightman `W1` and Jost-point `W5`) directly from `SatisfiesOS` alone is the classical Osterwalder–Schrader II theorem (1975).

---

## 8. The proposed recurrence across physical scales

The motivating example — **void $\to$ distinction $\to$ dark energy $\to$ $\varphi$-channel potential $\to$ dark matter (lattice weight) $\to$ vacuum energy $\to$ particles $\to$ baryonic mass $\to$ planet $\to$ star $\to$ black hole $\to$ new universal epoch** — has twelve positions ($12^2 = 144$ ordered pairs). What repeats mathematically is precise: the same rule for adding levels, the same normalized weighting at each branch, and the same bound independent of depth. None of these physical analogies is used as a premise in any Lean theorem.

---

## Verification

From `lean-foundation` with the pinned Lean 4.36.0 toolchain:

```sh
lake build PhysicsTree.Core.SigmaShellBinding
lake build PhysicsTree.Gauge.YangMillsMasterClosure
lake build PhysicsTree.Gauge.SigmaContinuumWightman
lake build PhysicsTree
```

`sigma_shell_binding` has a zero-axiom guard; `yang_mills_master_closure`, `sigma_continuum_wightman_facts`, and `unified_physics_tree_verified` have compile-time guards verifying `[propext, Classical.choice, Quot.sound]` only. The finite `2I` connection branch can be checked separately with `lake build PhysicsTree.Gauge.DescentConnection PhysicsTree.Gauge.SuperClay`.
