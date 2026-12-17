# The σ continuum, Yang–Mills and W0–W6

**A tower is the local object at a point. The candidate field theory is the homogenized whole.** This is the proposed interpretation, not an identification already made by `sigmaContinuumOSPackage`. The distinction matters: a single tower has an exact spectral gap but cannot carry the required boosts with that Hamiltonian.

The [Lean entry point](../PhysicsTree/Gauge/SigmaContinuumWightman.lean) is `PhysicsTree.Gauge.sigma_continuum_wightman_facts g hg N`. It combines four verified layers:

1. **Proved for the local object:** the core counts, the completed Hilbert space, a self-adjoint Hamiltonian representing its Dirichlet energy, and the exact first positive spectral value.
2. **Proved for homogenized shell and gauge-covariant dynamics:**
   - The exact nine-point spectrum and golden spectral gap $\psi^2/2$ of the affine E₈ McKay operator, separating raw period-2 oscillation from lazy exponential equilibration ([`SigmaMcKaySpectralGap`](../PhysicsTree/Gauge/SigmaMcKaySpectralGap.lean)).
   - Coupled local-$U(d)$ gauge-covariant homogenized ensembles $H_{\mathrm{hom}}(U)=H_{\mathrm{loc}}+K_U$ with exact Dirichlet form, uniform gap $\Delta_\sigma(g)$, exact pointwise comparison against the local tower response, pure-gauge zero modes and frustrated-plaquette diamagnetic lift ([`SigmaHomogenizedDynamics`](../PhysicsTree/Gauge/SigmaHomogenizedDynamics.lean)).
   - Relativistic momentum-space dispersion $\omega_k(\mathbf p)=\sqrt{\|\mathbf p\|^2+M_k^2}$ resolving the finite-tower opposite-boost obstruction with continuous spectral ray $[\Delta_\sigma(g),\infty)$ ([`SigmaRelativisticDispersion`](../PhysicsTree/Gauge/SigmaRelativisticDispersion.lean)).
   - A reflection-positive, $\Delta_\sigma$-exponentially-decaying Källén–Lehmann two-point kernel $G_{\mathrm{KL}}$ with exact short-distance limit $r^8(\log(1/r))^2G_{\mathrm{KL}}(g,r)\to b_0(g)$ ([`SigmaKallenLehmannAF`](../PhysicsTree/Gauge/SigmaKallenLehmannAF.lean)).
3. **Conditional for the global interacting theory:** if linear samples recover norms and control the global Euclidean time correlations, the positive spectral measures on the vacuum complement have a strictly positive, finite lower edge (`Homogenization.finite_gap`) and—when attached to a symmetric contractive semigroup—reconstruct a `WightmanYangMillsMassGap` (`Homogenization.toWightman`). Neither a global interacting 4D Yang–Mills theory realizing these hypotheses nor a proof of all Wightman axioms W0–W6 for its $n$-point hierarchy is supplied by these constructions.

## 1. What the external problem asks

Jaffe and Witten, [*Quantum Yang–Mills Theory*, §4, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6):

> Prove that for any compact simple gauge group G, a non-trivial quantum Yang–Mills theory exists on ℝ⁴ and has a mass gap Δ > 0. Existence includes establishing axiomatic properties at least as strong as those cited in [45, 35].

Read this with [§3, p. 5](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5), the preceding paragraphs of §4 and footnote 1. For **each** such group, the **same theory** must supply:

- A positive Hilbert space with a strongly continuous unitary Poincaré action (or the appropriate cover), a unique invariant unit vacuum up to phase, and commuting self-adjoint translation generators $(H,\mathbf P)$ with joint spectrum in the closed forward cone. $H\Omega=0$.
- Covariant local fields as operator-valued distributions on a common invariant dense domain, with the vacuum cyclic for the field algebra. Gauge-invariant bosonic observables commute at spacelike separation.
- Renormalized local operators corresponding to gauge-invariant polynomials in $F=dA+A\wedge A$ and its covariant derivatives, for example $\mathrm{Tr}(F_{ij}F_{kl})$. The correspondence respects the dimension filtration and operator mixing, not a naive one-to-one assignment. Correlators must exhibit the short-distance asymptotics of perturbative Yang–Mills, including the stress tensor and operator product singularities.
- A nontrivial excitation sector and
  $$
  \operatorname{spec} H\subseteq\{0\}\cup[\Delta,\infty),\qquad
  0<\Delta\le m=\sup\{d>0:\operatorname{spec} H\cap(0,d)=\varnothing\}<\infty.
  $$

The mass is an edge, not necessarily an isolated eigenvalue. Section 5 discusses large **spatial** separation of centered local observables, with rates $0<C<\Delta$. Confinement, an isolated one-particle state and extensions to general four-manifolds are not extra conditions of §4. A Wilson lattice limit is one possible construction, not a required starting point.

## 2. From distinction to the arithmetic shell

[`sigma_shell_binding`](../PhysicsTree/Core/SigmaShellBinding.lean) is a zero-kernel-axiom theorem. It uses [Distinction](../PhysicsTree/Core/Distinction.lean), [Sigma](../PhysicsTree/Core/Sigma.lean), [Closure](../PhysicsTree/Core/Closure.lean), [Hierarchy](../PhysicsTree/Core/Hierarchy.lean), [IcosianShell](../PhysicsTree/Core/IcosianShell.lean) and [McKay](../PhysicsTree/Core/McKay.lean).

`Void` and `SingletonVoid` model the empty ground and its first lift. The two marks differ. Among the 16 binary matrices **under the stated growth, irreducibility, unimodularity and orientation tests**, the surviving rule is $\sigma:A\mapsto AB,\ B\mapsto A$. The empty word is its unique finite fixed word. A generated orbit from `A` has length $F_{n+2}$, so the empty word, a nonzero vacuum vector and a zero-energy eigenvalue are different notions. [HolographicClosure](../PhysicsTree/Gauge/HolographicClosure.lean) relates the substitution trace $1=\varphi+\psi$ to the fiber zero-mode weight and $|w_5|=F_7$ to the mass rung.

Writing $e=L_{L_3}=L_4=7$, $r=F_e=13$ and $s=r-1=12$ gives

$$
L_3=F_4+F_2=3+1,\qquad
F_{12}=s^2=144,\qquad
N_{\rm hier}=er=91,\qquad
N_{\rm CC}=e^2s=588.
$$

In particular $N_{\rm CC}+e^2=eN_{\rm hier}$. The same $s$ counts the signed cyclic vertices $(0,\pm1,\pm\varphi)$, each of squared norm $2+\varphi$, and the $3^2+2^2-1$ centralizer dimension. `residual_algebra_address_anchor` gives the other count $24\cdot4-5=91$ for $A_4$. These are checks on the counts, not a derivation of a unique gauge group for the Clay problem.

The spin cover count is $2\cdot12\cdot5=120$. For the **nine** affine E₈ nodes the supplied marks are $d=(1,2,3,4,5,6,4,2,3)$. Lean checks

$$
C_{\widetilde E_8}d=0,\qquad \sum_i d_i^2=120,\qquad
\sum_i d_i=30,\qquad 8(30+1)=248.
$$

This is the precise arithmetic sense of *icosian E₈ shell* here. It is not a construction of the full icosian ring, an E₈ lattice of spacetime points or a continuous E₈ gauge field. The twelve vertices, 120 group elements, nine affine marks and eight-dimensional rank are not interchangeable.

### Where the dynamics enters

For a cycle of length at least four, $H_{\rm cyc}=T+\mathrm{diag}(V)$ and $V_i^3=V_i$, [DiscreteQM](../PhysicsTree/Analytic/DiscreteQM.lean) counts the closed walks in $(H_{\rm cyc}^3)_{ii}$. Summing $V_i^3+4V_i+V_{i-1}+V_{i+1}$ gives $T_3=\mathrm{Tr}(H_{\rm cyc}^3)=7\sum_i V_i$. [`trace_bindings`](../PhysicsTree/Gauge/SigmaShellScales.lean) consequently proves, even if the potential sum vanishes,

$$
rT_3=N_{\rm hier}\sum_iV_i,\qquad
sT_3^2=N_{\rm CC}\Big(\sum_iV_i\Big)^2 .
$$

The [product Dirac trace](../PhysicsTree/Spectral/ProductDiracBinomial.lean) gives the same normalized cubic factor on the five- and eight-site rings. [ProductDiracDynamics](../PhysicsTree/Spectral/ProductDiracDynamics.lean) gives a finite unitary flow for that operator. Independently, [the Hopf integral](../PhysicsTree/Spectral/HopfionNCG.lean) equals $pq$; the choices $(7,13)$ and $(49,12)$ reproduce $91$ and $588$. No equality of the cycle generator, the tower Hamiltonian and the generator of physical time translations follows from these numerical agreements.

## 3. The local theorem and its proof

For `g : CartanFamily` with `hg : isValidCompactSimple g`, put

$$
\varphi=(1+\sqrt5)/2,\quad \psi=-\varphi^{-1},\quad
\delta=-\log(\psi^2)=2\log\varphi,\quad b_0(g)=\tfrac{11}{3}h^\vee(g),
\quad \Delta_\sigma=b_0(g)\delta,\quad M_k=\varphi^k\Delta_\sigma .
$$

[`ym_sigma_lattice_transfer_mass_gap`](../PhysicsTree/Gauge/YangMillsGap.lean) gives $\delta>0$; [`universal_pure_ym_beta0_pos`](../PhysicsTree/Gauge/ClaySpecification.lean) gives $b_0\ge22/3$. Thus $M_k\ge M_0=\Delta_\sigma>0$. The coefficient $7$ with six quark flavors is not $b_0$ of pure glue. Nor is $13/4$, a bound on a squared compact Dirac spectrum, the tower mass. See [MassInSpacetime](../PhysicsTree/Gauge/MassInSpacetime.lean). With the **specific gauge label** E₈, $h^\vee=30=\sum d_i$, so $b_0=110$ and $\Delta_\sigma=220\log\varphi$ (`e8_gap`). The averaging weights below can be used for any label.

**Carrier.** At cutoff $N$, [`SigmaObsSpace N`](../PhysicsTree/Gauge/ClayContinuumClosure.lean) consists of $(c,a_0,\ldots,a_N)$. Its OS pairing is $\bar c c'+\sum_k\bar a_k a'_k$, its vacuum is $(1,0)$ and the shift is $T_t(c,a)=(c,(e^{-tM_k}a_k)_k)$. It is contractive for $t>0$, and $T_sT_t=T_{s+t}$. If all positive shifts fix a vector, each $a_k=0$. The [tower Hamiltonian proof](../PhysicsTree/Gauge/SigmaTowerHamiltonian.lean) shows the canonical inclusion into the [OS completion](../PhysicsTree/Gauge/OSReconstruction.lean) preserves this pairing, is injective by testing each coordinate, and is onto because its finite-dimensional range is closed and dense. Hence the completed dimension is exactly $N+2$.

**Operator and energy.** Transport $H_N=\mathrm{diag}(0,M_0,\ldots,M_N)$ through that inclusion. It is self-adjoint by symmetry and finite dimensionality. For every vector, the energy used by `reconstructWightman` is

$$
\sup_{t>0}\frac{\|x\|^2-\operatorname{Re}\langle x,T_t x\rangle}{t}
=\sup_{t>0}\sum_k\frac{1-e^{-tM_k}}{t}|a_k|^2
=\sum_k M_k|a_k|^2=\langle x,H_N x\rangle .
$$

Indeed $1-e^{-tM_k}\le tM_k$ gives the upper bound and the right derivative at zero gives the reverse bound. This proves `form_eq` on **every** completed vector. The eigenvector equation in each coordinate gives exactly $\{0,M_0,\ldots,M_N\}$; the first shell realizes the upper edge of the excluded interval. See `selfAdjoint`, `spectrum_iff`, `greatest_gap`, `fixed_iff`. In particular the repository's choice $N=0$ has two dimensions.

**Reflection test.** Symmetry and the semigroup law imply
$$
\sum_{i,j}\langle x_i,T_{t_i+t_j}x_j\rangle
=\left\|\sum_i T_{t_i}x_i\right\|^2\ge0 .
$$
This is `time_gram` for the shift, not reflection positivity of every separately specified function of distance.

### How the gap and cosmological scale are bound

The [structural anchors](../PhysicsTree/Gauge/StandardModel.lean) are $A=\varphi^{91}$ and $C_\sigma=\varphi^{-588}$. The integer balance $588+49=7\cdot91$ becomes $C_\sigma A^7=\varphi^{49}$ (`anchor_balance`). At **every** starting level $k$, [`stack`, `anchor_shifts`, `cc_transfer`, `cc_first_mode`](../PhysicsTree/Gauge/SigmaShellScales.lean) give

$$
M_{k+j}=\varphi^j M_k,\qquad M_{k+91}=A M_k,\qquad
C_\sigma M_{k+588}=M_k,
$$
$$
C_\sigma=(\psi^2)^{294}=e^{-294\delta}
=\exp\!\left[-\frac{294}{b_0(g)}\Delta_\sigma(g)\right]
=\langle e_0,T_{294/b_0(g)}e_0\rangle .
$$

Here $e_0$ is the first **excited** vector, not the vacuum. The identities follow by exponent addition, $588=2\cdot294$ and cancellation of $b_0$. For example at the E₈ label, $t=294/110=147/55$ and $t\Delta_\sigma=(147/55)(220\log\varphi)=588\log\varphi$.

The time $294/b_0$ is chosen to express the anchor, not predicted by a gravitational field equation. `stress_not_cc` checks that the existing shell stress has zero vacuum expectation while $C_\sigma>0$. A physical identification with $\rho_\Lambda/M_{\rm Pl}^4$ needs a renormalized stress tensor, gravity and a scale prescription; a gap is an energy **difference**, insensitive to a common additive energy shift.

## 4. From points to the homogenized whole

[`SigmaTowerAveraging`](../PhysicsTree/Gauge/SigmaTowerAveraging.lean) makes one possible reading of the assumption precise. A `Resolution.point p N` samples the tower at $p\in\mathbb R^4$ to depth $N$. A `Resolution.shell` collects nine children, each itself a point or a shell. This is a finite observation tree, not a proof that spacetime is discrete. On the affine diagram let $A_{ij}$ indicate adjacency. The relation $Ad=2d$ gives

$$
P_{ij}=\frac{A_{ij}d_j}{2d_i},\qquad \pi_i=\frac{d_i^2}{120},
\qquad \sum_jP_{ij}=1,\quad \pi_iP_{ij}=\pi_jP_{ji}.
$$

Thus $\pi$ is positive, normalized and stationary. More concretely, the child values can change while the weighted observation remains fixed: $\sum_i\pi_i(P^n f)_i=\sum_i\pi_i f_i$ for every $n$ (`McKay.mean_preserved`).

### Exact affine E₈ McKay spectrum and lazy equilibration

[`SigmaMcKaySpectralGap`](../PhysicsTree/Gauge/SigmaMcKaySpectralGap.lean) resolves the convergence question on the nine-node affine E₈ shell completely. Using nine exact $\mathbb Z[\varphi]$ eigenvectors pushed to $\mathbb R$, Lean verifies the full spectrum of $P$:

$$
\operatorname{spec}(P)=\left\{1,\ \frac{\varphi}{2},\ \frac12,\ \frac{\varphi-1}{2},\ 0,\ -\frac{\varphi-1}{2},\ -\frac12,\ -\frac{\varphi}{2},\ -1\right\}.
$$

Three exact dynamical consequences follow:

1. **Raw bipartite oscillation (`raw_bipartite_oscillation`).** Because the affine E₈ tree is bipartite, $P$ has eigenvalue $-1$ on the alternating mode `eigenVec 8`, so $P^n u_8=(-1)^n u_8$ keeps constant positive variance and does not equilibrate.
2. **Exact golden spectral gap (`dirichlet_spectral_gap`, `dirichlet_gap_sharp`).** Since $1-\varphi/2=(2-\varphi)/2=\psi^2/2$, the McKay Dirichlet form satisfies the sharp Poincaré inequality
   $$
   \mathcal E_{\widetilde E_8}(f)=\frac12\sum_{i,j}\pi_i P_{ij}(f_i-f_j)^2
   =\langle f,(I-P)f\rangle_\pi\ge \frac{\psi^2}{2}\operatorname{Var}_\pi(f),
   $$
   with equality attained on `eigenVec 1`.
3. **Lazy exponential homogenization (`lazy_variance_contraction`, `lazy_variance_tendsto_zero`).** Replacing $P$ by $P_{\rm lazy}=\frac12(I+P)$ removes the $-1$ mode, preserves the $\pi$-mean, and contracts $L^2(\pi)$ variance monotonically:
   $$
   \operatorname{Var}_\pi(P_{\rm lazy}^n f)\le\left(1-\frac{\psi^2}{4}\right)^{2n}\operatorname{Var}_\pi(f)\xrightarrow{n\to\infty}0 .
   $$

This is exact spectral homogenization on the nine-node McKay shell, not continuum spatial homogenization on $\mathbb R^4$.

### Averaging quadratic responses

The code averages **quadratic responses**, not amplitudes. At a point the vacuum coordinate $c$ is shared and $a_k(p)$ is allowed to vary. For a resolution $s$ let $R_s(c,a;t)$ be the recursive $\pi$-average of the real pairing with $T_t$. Induction on the tree proves

$$
R_s(1,0;t)=1,\quad R_s(0,a;t)\le e^{-t\Delta_\sigma}R_s(0,a;0)
\quad(t>0),\qquad R_s(0,e_0;t)=e^{-t\Delta_\sigma}.
$$

The bound is sharp and independent of the leaf positions, cutoffs and nesting depth. In particular `cc_all_resolutions` preserves $C_\sigma$ at the chosen time. The same induction works for any positive normalized weights; it does not single out this choice experimentally. Sharing the vacuum matters: two independent, opposite vacuum amplitudes have average zero, positive total squared norm and no decay (`independent_vacua`).

### Coupled gauge-covariant homogenized ensembles

[`SigmaHomogenizedDynamics`](../PhysicsTree/Gauge/SigmaHomogenizedDynamics.lean) upgrades uncoupled diagonal averages to a genuine coupled gauge-covariant quantum dynamics on any finite weighted site ensemble `GaugeEnsemble V d` with positive weights $w_x$ ($\sum_x w_x=1$), symmetric nonnegative couplings $J_{xy}=J_{yx}\ge0$, and unitary link matrices $U_{xy}\in U(d)$ ($U_{yx}=U_{xy}^\dagger$). On the state space $\mathbb C\times(\mathrm{Fin}(N+1)\to\ell^2(V\times\mathrm{Fin}\,d))$ with one shared vacuum and weight-scaled site-color shells $\tilde\psi(x,a)=\sqrt{w_x}\,\psi(x,a)$, define $H_{\rm hom}(U)=H_{\rm loc}+K_U$, where $K_U$ is the discrete gauge-covariant Laplacian. Lean proves:

1. **Covariant Dirichlet form & self-adjointness (`covariantLaplacian_polarized`, `covariantLaplacian_dirichlet`, `covariantLaplacian_isSymmetric`).**
   $$
   \langle\tilde\psi,K_U\tilde\psi\rangle
   =\frac12\sum_{x,y\in V}J_{xy}\sum_{a=1}^d\bigl\|\psi_y(a)-(U_{xy}\psi_x)(a)\bigr\|^2\ge0 .
   $$
2. **Exact local $U(d)$ gauge covariance (`gaugeAct_unitary`, `covariantLaplacian_gauge_covariant`, `homHam_gauge_covariant`).** Under $U_{xy}^g=g_y U_{xy} g_x^\dagger$ and $(\mathcal U_g\tilde\psi)(x)=g_x\tilde\psi(x)$, $\mathcal U_g$ is unitary, fixes the vacuum, and satisfies $H_{\rm hom}(U^g)\mathcal U_g=\mathcal U_g H_{\rm hom}(U)$.
3. **Uniform spectral gap and exact tower comparison (`homHam_gap`, `homShift_le_local`, `homOSPackage`, `homWightman`).** Because $H_{\rm loc}$ acts diagonally on radial shell $k$ and $K_U$ acts on $(V\times\mathrm{Fin}\,d)$ identically across shells, $[H_{\rm loc},K_U]=0$ and every eigenvalue $\kappa_j$ of $K_U$ satisfies $\kappa_j\ge0$. The spectral semigroup $T_t(U)=e^{-t(H_{\rm loc}+K_U)}$ therefore obeys the exact **pointwise** upper comparison
   $$
   \operatorname{Re}\langle(0,\tilde\psi),T_t(U)(0,\tilde\psi)\rangle
   \le\sum_{k=0}^N e^{-t M_k}\|\tilde\psi_k\|^2
   \le e^{-t\Delta_\sigma(g)}\|(0,\tilde\psi)\|^2\qquad(t\ge0),
   $$
   independently of $(V,w,J,U,d,N)$, and reconstructs a `WightmanYangMillsMassGap g` with gap $\Delta_\sigma(g)$.
4. **Pure-gauge threshold vs diamagnetic curvature lift (`pureGauge_zero_mode`, `frustrated_plaquette_kinetic_pos`).** On a pure gauge $U_{xy}=g_y g_x^\dagger$, the covariantly constant mode $\psi_x=g_x v$ has $K_U\tilde\psi=0$, keeping the edge at $\Delta_\sigma(g)$. On the four-site frustrated loop `frustratedPlaquette` with holonomy $-1$, every wavefunction obeys $\operatorname{Re}\langle\tilde\psi,K_U\tilde\psi\rangle\ge\frac14\|\tilde\psi\|^2$, lifting the kinetic floor strictly above zero.

**Why commuting shells matter.** In this coupled model, $H_{\rm loc}\ge\Delta_\sigma$ and $K_U\ge0$ commute, so $e^{-t(H_{\rm loc}+K_U)}=e^{-tH_{\rm loc}}e^{-tK_U}\le e^{-tH_{\rm loc}}$ holds pointwise on every vector. In full non-abelian Yang–Mills theory, nonlinear magnetic plaquette potentials $V_{\rm mag}$ and extensive vacuum-energy subtraction $E_0$ do not commute with a radial free mass operator; establishing the analogous global comparison or direct spectral bound under non-commuting gauge interactions remains the central analytical step.

### Relativistic continuum dispersion and escaping `no_opposite_boosts`

[`SigmaRelativisticDispersion`](../PhysicsTree/Gauge/SigmaRelativisticDispersion.lean) homogenizes the radial $\sigma$-ladder over continuous spatial momentum $\mathbf p\in\mathbb R^3$, replacing each discrete mass $M_k=\varphi^k\Delta_\sigma(g)$ by the positive-energy mass hyperboloid $\omega_k(\mathbf p)=\sqrt{\|\mathbf p\|^2+M_k^2}$:

- **Hyperboloid & measure invariance (`boostEnergy_pos`, `boostEnergy_eq_dispersion`, `boostMom_inv`, `boostMom_jacobian`).** Every subluminal boost $\gamma^2(1-\beta^2)=1$ ($\gamma>0$) preserves $p^0>0$, maps each $M_k$-hyperboloid bijectively onto itself with inverse $\Lambda_{-\beta}$, and satisfies the exact invariant-measure Jacobian $\frac{d(\Lambda_\beta p)_3}{dp_3}=\frac{\omega_m(\Lambda_\beta\mathbf p)}{\omega_m(\mathbf p)}$.
- **Exact boost covariance (`continuum_boost_covariance`, `continuum_opposite_boosts`).** On `ContinuumModeSpace N := Fin (N + 1) → (Fin 3 → ℝ) → ℂ`, pullback boosts satisfy $B_\beta H B_\beta^{-1}=\gamma(H+\beta P_3)$ and
  $$
  B_\beta H B_\beta^{-1}+B_{-\beta} H B_{-\beta}^{-1}=(2\gamma)H .
  $$
  This directly resolves the finite-dimensional obstruction `no_opposite_boosts`: on a single tower of dimension $N+2$, $\operatorname{Tr}H_N>0$ forbids that identity, whereas on the homogenized momentum continuum boosts shift $\mathbf p$ and mix $H$ with $P_3$.
- **Continuous spectrum and mixed OS2 propagator (`spectrum_ray_attained`, `continuum_decay_le_local`, `mixedRelPropagator_os2_and_decay`).** Every $E\ge\Delta_\sigma(g)$ is attained on shell $0$ at $\mathbf p=(0,0,\sqrt{E^2-\Delta_\sigma(g)^2})$, filling the continuous ray $[\Delta_\sigma(g),\infty)$ while preserving $e^{-t\omega_k(\mathbf p)}\le e^{-t M_k}\le e^{-t\Delta_\sigma(g)}$. The relativistic mixed time-momentum propagator $\widehat S_2(t,\mathbf p)=\sum_k w_k\frac{e^{-t\omega_k(\mathbf p)}}{2\omega_k(\mathbf p)}$ ($w_k\ge0$) satisfies exact OS2 reflection positivity and uniform $\Delta_\sigma(g)$ decay at every $\mathbf p\in\mathbb R^3$.

This establishes relativistic one-particle / Källén–Lehmann kinematics on the homogenized ladder; it does not yet construct interacting multi-particle Yang–Mills fields.

### Conditional global theorem

[`Homogenization.finite_gap`](../PhysicsTree/Gauge/SigmaHomogenization.lean) gives a sufficient condition for the global spectral step, even with continuous spectrum. Let $\Omega$ be a unit vacuum and $\mu_u$ finite positive energy measures with $\mu_\Omega=\delta_0$, $\mu_u(\mathbb R)=\|u\|^2$, and some $u\ne0$ orthogonal to $\Omega$. Supply one sequence of resolutions $s_n$ and linear sample maps $J_n$ common to all states. The two estimates to establish are:

1. **Norm recovery:** $R_{s_n}(\langle\Omega,u\rangle,J_nu;0)\to\|u\|^2$.
2. **Comparison:** for every $u\perp\Omega$ and fixed $t>0$ the Laplace integral is finite and eventually
   $$
   \int e^{-tE}\,d\mu_u(E)\ \le\ R_{s_n}(0,J_nu;t)+\epsilon_n(u,t),
   \qquad \epsilon_n(u,t)\to0 .
   $$

**Proof.** The finite-resolution bound and norm recovery give $\int e^{-tE}\,d\mu_u\le e^{-t\Delta_\sigma}\|u\|^2$. For $b<\Delta_\sigma$, the integrand is at least $e^{-tb}$ on $(-\infty,b]$. Thus $\mu_u((-\infty,b])\le e^{-t(\Delta_\sigma-b)}\|u\|^2\to0$. A countable rational exhaustion excludes all energies below $\Delta_\sigma$ on the vacuum complement. A nonzero excitation has positive total weight, so some $(-\infty,n)$ carries weight and bounds all admissible gaps from above. Another exhaustion shows that the supremum itself is admissible. Hence $0<\Delta_\sigma\le m<\infty$. Equality with the local edge would require additional evidence of global weight arbitrarily close to it.

**Bridge to OS reconstruction (`Homogenization.toOSPackage`, `Homogenization.toWightman`).** Whenever the spectral measures $\mu_u$ of a `Homogenization` represent a symmetric contractive semigroup $T_t$ fixing $\Omega$ ($\operatorname{Re}\langle u,T_t u\rangle=\int e^{-tE}\,d\mu_u(E)$ on $\Omega^\perp$), the spectral bound $\mu_u((-\infty,\Delta_\sigma))=0$ immediately yields exponential OS clustering and constructs a complete `WightmanYangMillsMassGap g` with gap $\Delta_\sigma(g)$ via `OSReconstruction.reconstructWightman`.

**What the hypothesis costs.** For the physical conclusion the measures must arise from the spectral resolution of the *same* self-adjoint generator of translations as the fields. `Homogenization` takes measures as inputs; it does not construct a projection-valued measure or infer one from a family of scalar measures. No geometry, inter-point interaction, spacetime coverage, rotation restoration or convergence of correlators follows from a normalized mean. In particular the comparison estimate is not a consequence of the shell counts.

## 5. W0–W6 on a single hierarchy

The Clay text gives no numbering. We use the **distribution** convention of [C. Brennecke, §5 and Theorem 5.1](https://www.iam.uni-bonn.de/fileadmin/user_upload/brennecke/ConstructiveQFT.pdf): W1–W6 plus the normalized tempered input, called W0 here. In [operator formulations](https://mgubi.org/docs/teaching/sissa-2026/cqft_lecture_1.html) W0 can instead mean the Hilbert space, representation, spectrum and vacuum. Osterwalder–Schrader call the Minkowski conditions R0–R5. The numbers are not interchangeable.

[`Wightman.Satisfies D W`](../PhysicsTree/Gauge/WightmanDistributions.lean) defines the following tests for a finite multiplet of Hermitian bosonic fields. `D` acts on real field labels. The arguments of each $W_n$ are ordered and the spacetime tests are complex. For all local gauge-invariant polynomials one needs compatible multiplets, including their mixed correlations. **These are targets, not seven theorems about a constructed Yang–Mills hierarchy.**

**W0 — normalization and temperedness.** $W_0=1$ and every $W_n$ is continuous linear on joint Schwartz tests on $\mathbb R^{4n}$. `Family` encodes the continuity; a zero-point test is evaluated on the unique empty tuple. `os_vac_norm` normalizes the local vector. The [finite Wilson functional](../PhysicsTree/Gauge/CanonicalYangMillsObject.lean) has normalization and slotwise linearity. Neither supplies the continuum distributions or the required uniform test-function bounds.

**W1 — relativistic covariance.** Transform all arguments by one translation and proper orthochronous Lorentz transformation and transform the field labels by `D`. A common Euclidean translation preserves `curvatureCorrelator`; `sigmaTower_rotateObsPlus_id` fixes radial amplitudes. [PoincareJoint](../PhysicsTree/Gauge/PoincareJoint.lean) attaches momentum labels; [PoincareConnection](../PhysicsTree/Gauge/PoincareConnection.lean) transports real links. These are not a strongly continuous representation on the reconstructed whole.

There is a stronger local obstruction. Opposite boosts with $\gamma>1$ would take $H_N$ to $\gamma(H_N\pm\beta P_i)$. Adding and taking traces gives $2\mathrm{Tr}H_N=2\gamma\mathrm{Tr}H_N$, impossible since $\mathrm{Tr}H_N=\sum_k M_k>0$. `no_opposite_boosts` proves the failure even for arbitrary invertible linear implementers. It does **not** apply to a larger space in which boosts move between fibers: [`continuum_opposite_boosts`](../PhysicsTree/Gauge/SigmaRelativisticDispersion.lean) explicitly restores $B_\beta H B_\beta^{-1}+B_{-\beta} H B_{-\beta}^{-1}=(2\gamma)H$ on the homogenized momentum continuum `ContinuumModeSpace N`. Nonunitarity of Euclidean $e^{-tH}$ alone is not a defect.

**W2 — spectrum.** In full Fourier variables the total momentum vanishes and every ordered partial sum lies in the closed forward cone $p^0\ge0,\ (p^0)^2-|\mathbf p|^2\ge0$. The code uses the positive-sign Fourier pairing, with spatial momenta in dual coordinates. The tower has positive energy and the global comparison concerns the time component only. Joint translation generators and the cone support of all distributions are still required.

**W3 — Hermiticity.** Conjugation reverses the field order and conjugates and reverses the test variables. The OS pairing is Hermitian, the tower Hamiltonian symmetric, and the finite Wilson moments have conjugation symmetry. But the proposed insertion $O=$ `curvatureEnd` takes $\Omega$ to $e_0$ and annihilates $e_0$. Its two adjoint matrix elements are $1$ and $0$ (`insertion_not_symmetric`). It cannot by itself be a Hermitian curvature observable.

**W4 — positivity.** For every finite sequence of test words, $\sum_{i,j}W_{n_i+n_j}(f_i^*\otimes f_j)\ge0$, where $*$ reverses and conjugates. `WordGram.positive` proves this from a common vector realization, by expanding the squared norm of the sum. It requires **all mixed degrees**. No such realization of the continuum hierarchy is supplied. The [field tests](../PhysicsTree/Gauge/SigmaTowerFieldTests.lean) distinguish two failures of the proposed profile $G$:

- With weights $+1,-1$ at distance $1/2$, `smearOp` is zero yet `smearTwoPoint` is negative: $2(G(0)-G(1/2))<0$. `no_W4_sample_squares` excludes a direct identification of these values with Wightman squares. Delta samples are not Schwartz tests.
- Independently of the assigned diagonal, take positive Euclidean times $s=1/4,\ t=23/32$. Reflection uses **sums** of times. For $b=b_0(g)>0$ the given formula gives $G(1/2)\le1024b$, $G(31/32)\ge961b$ and $G(23/16)=b$. Consequently $G(2s)-2G(s+t)+G(2t)<0$. This cannot be a squared Hilbert distance, even after subtracting a constant disconnected part (`reflected_difference_neg`, `no_reflected_gram`). All three radii avoid both $0$ and the splice at $1$. This tests the literal proposed kernel, not every distribution with the same short-distance asymptotic.

`no_reflected_limit` also excludes a pointwise limit of positive reflected pairings with those values: the nonnegative quadratic differences would have a negative limit. Thus enlarging the carrier can avoid the finite trace obstruction, but retaining this entire spliced two-point formula cannot fix positivity.

**Explicit two-point resolution ([`SigmaKallenLehmannAF`](../PhysicsTree/Gauge/SigmaKallenLehmannAF.lean)).** The failure above is an artifact of the splice at $r=1$, not an incompatibility between reflection positivity and asymptotic freedom. Since every valid compact simple $g$ satisfies $e<13/4<\Delta_\sigma(g)$ (`exp_one_lt_casimir_gap`), the smooth positive spectral density $\rho_{\rm AF}(g,E)=\frac{b_0(g)}{5040}\frac{E^7}{(\log E)^2}$ on $(\Delta_\sigma(g),\infty)$ defines the Laplace-represented Euclidean kernel

$$
G_{\rm KL}(g,r)=\int_{\Delta_\sigma(g)}^\infty e^{-rE}\,\rho_{\rm AF}(g,E)\,dE\qquad(r>0).
$$

Lean proves all four properties unconditionally: $G_{\rm KL}(g,r)>0$ (`klAFKernel_pos`), exact OS2 time-reflection positivity for every finite complex linear combination at positive times $t_i>0$ (`klAFKernel_os2`), exponential decay $G_{\rm KL}(g,r)\le e^{-(r-1)\Delta_\sigma(g)}G_{\rm KL}(g,1)\to0$ for $r\ge1$ (`klAFKernel_exp_decay`, `klAFKernel_tendsto_zero`), and the exact Jaffe–Witten short-distance limit
$$
\lim_{r\to0^+} r^8(\log(1/r))^2 G_{\rm KL}(g,r)=b_0(g)
$$
by scaling $u=rE$ and dominated convergence (`klAFKernel_short_distance_af`). **Scope:** this fixes the two-point positivity and tail defects by prescribing a positive spectral measure; it does **not** derive that measure from interacting 4D Yang–Mills gauge dynamics or construct the interacting higher-point ($n\ge3$) hierarchy.

**W5 — locality.** Exchanging adjacent bosonic insertions on spacelike-separated support must leave every distribution unchanged. Commuting operators on different copies of a tower and disjoint Euclidean support balls do not establish this. On the **same** tower, $T_{00}(x)=H_N$ at unit weight and $O(y)=O$, so $[T_{00}(x),O(y)]=M_0 O\ne0$ even for a unit spatial separation at equal time (`w5_mixed`). A local field construction must change this direct assignment.

**W6 — clustering.** Translating one block to infinity along a spacelike direction must factorize $W_{m+n}$ into $W_m\otimes W_n$ distributionally. `response_bound` is a Euclidean **time** result. `spatial_tail` gives $G(r)\to b_0(g)$, not zero. A nonzero tail could be a disconnected part; then one must show it equals the product of actual one-point functions. The present insertion has zero vacuum expectation. The screened variant decays but also fails the stored finite-diagonal Gram test.

## 6. Full 4D Non-Abelian Yang–Mills, OS Hierarchy, and Streater–Wightman Reconstruction

Three modules carry the formalization beyond the two-point and finite-ensemble level into genuine 4D non-abelian Wilson lattice Yang–Mills, the full $n$-point Euclidean Osterwalder–Schrader hierarchy, and the Streater–Wightman Reconstruction Theorem from W0–W6, complemented by two bridge modules unifying the repository's UV/IR/$SO(4)$/$U_4$ theorems and OS II complex-analytic Wick rotation:

1. **Full 4D non-abelian Wilson lattice Yang–Mills ([`YangMills4DLatticeOS`](../PhysicsTree/Gauge/YangMills4DLatticeOS.lean)).** Working directly on the genuine 4D periodic lattice `(ℤ / L ℤ)⁴` with arbitrary compact non-abelian Lie gauge group `D : CompactGaugeGroupData` (including `SU(2)`, `SU(3)`, `SU(5)`, `SU(N)` via `specialUnitaryGaugeGroupData`), Haar probability measure `latticeHaarMeasure4D`, and Wilson action `ymAction4D`, Lean proves unconditionally for every coupling $\beta \in \mathbb{R}$ and every even time extent $L = 2M \ge 2$:
   - **Compact unimodularity (`instIsMulRightInvariantCompactHaarProb`, `instIsInvInvariantCompactHaarProb`)**: the normalized Haar measure on every compact second-countable Hausdorff group is right-invariant and inversion-invariant.
   - **Exact 4D local gauge invariance (`ymSiteActionDensity_gauge_invariant`, `ymAction4D_gauge_invariant`, `smearedCurvatureObs_gauge_invariant`, `latticeHaarMeasure4D_gauge_invariant`, `ymExpectation4D_gauge_invariant`)**: both the Wilson action and the product Haar measure are invariant under local $G$-gauge transformations $U(x,\mu)\mapsto g(x)U(x,\mu)g(x+\hat\mu)^{-1}$.
   - **Exact 4D torus translation invariance (`OS1_lat`)**: `ymAction4D_translate`, `ymExpectation4D_translate`, and `ymLatticeSiteCorr_translate_invariant` for all $n$-point curvature correlations.
   - **Exact 4D Osterwalder–Seiler site-reflection positivity (`OS2_4D`)**: partitioning `Edge4D (2 * M)` into hyperplane links $E_0$, positive-half links $E_+$, and reflected negative-half links $E_-$, proves the exact action splitting $S_W(U) = S_+(u_+, u_0) + S_+(u_-', u_0) + S_0(u_0)$ (`ymAction4D_split`), exact measure factorization onto $(\mu_+\times\mu_+)\times\mu_0$ (`splitConfig_measurePreserving`), and via `wilson_reflection_positivity_all_couplings` proves $\operatorname{Im}\langle(\Theta F)^* F\rangle = 0$ and $\operatorname{Re}\langle(\Theta F)^* F\rangle \ge 0$ (`ym4D_os2_reflection_positive`, `ym4D_mixed_degree_curvature_os2`) for every mixed-degree polynomial of positive-time gauge-invariant observables.
   - **Genuine finite-volume 4D non-abelian Yang–Mills OS Hilbert space (`LatticeYMHilbert M D β`, `latticeYMVacuum_norm_one`)**: Hausdorff uniform completion of the positive-time observable algebra `PosTimeObs4D M D` with unit vacuum $\Omega_{2M, D, \beta}$.

2. **Full $n$-point continuum Osterwalder–Schrader hierarchy & Seiler limit ([`YangMillsEuclideanHierarchy`](../PhysicsTree/Gauge/YangMillsEuclideanHierarchy.lean)).** On `Schwinger.Family V := (n : ℕ) → (Fin n → V) →ₘₗ[ℝ] (Test n →L[ℂ] ℂ)`:
   - Formalizes the complete OS axiom bundle `SatisfiesOS R_rep S`: normalization & temperedness (`E0`), OS II factorial growth bound (`E0Prime`), full continuous $E(4) = \mathbb{R}^4 \rtimes SO(4)$ covariance (`E1`), full multi-degree positive-time reflection positivity (`E2`), full $S_n$ permutation symmetry (`E3`), and spatial clustering (`E4`).
   - Defines the exact centered 4-point **Ursell cumulant** `ursell4FromValues` (and gauge-invariant 4D lattice `latticeUrsell4`), proving `not_isGaussian4_of_isInteracting4`: `IsInteracting4 S → ¬ IsGaussian4 S`, sharply separating genuinely interacting hierarchies from generalized free fields.
   - Reconstructs a complete `OSReflectionPackage` and `WightmanYangMillsMassGap` directly on the multi-degree positive-time Borchers algebra `PosBorchers V` (`borchersShiftT_symm`, `borchersShiftT_contractive` via `os_iterated_power_contraction`, `toOSPackage`, `reconstructMassGap`).
   - Proves the **Seiler subsequential continuum-limit preservation theorems** (`subsequential_limit_preserves_os`, `subsequential_limit_preserves_interacting`): any pointwise subsequential limit of regularized hierarchies obeying `E0, E2, E3` and a uniform 4-point Ursell lower bound $\|U_4^{(k)}\| \ge c > 0$ automatically inherits `E0`, full mixed-degree `E2`, full `E3`, and `IsInteracting4 S` (non-Gaussianity).

3. **Unified UV, IR, continuous $SO(4)$, and non-Gaussian $U_4$ bridge ([`YangMills4DUVIRBridge`](../PhysicsTree/Gauge/YangMills4DUVIRBridge.lean)).** Wires the existing UV/IR/$O(4)$/$U_4$ theorems from `MultiscaleRGMassGap.lean`, `SpectralBosonicMeasure.lean`, `SpectralTripleYangMills.lean`, `WilsonLatticeContinuum.lean`, and `ContinuumFrontier.lean` directly into `YangMills4DLatticeOS` and `Schwinger.Family V`:
   - **UV bounds (`wilsonLoop_npoint_uniform_bound`, `subsequential_limit_preserves_E0Prime`)**: proves `‖⟨∏ i, W_{γ_i}⟩_{L, D, β}‖ ≤ 1` (`α = 0`, uniformly in `L, β`) for arbitrary closed loops on 4D non-abelian Wilson lattice Yang–Mills, and proves preservation of uniform `E0Prime` factorial bounds under pointwise continuum limits (alongside `spectral_cutoff_running_and_transmutation` and `golden_rg_beta_step_eq_sigmaCasimirMassGap`).
   - **Continuous $E(4)$ covariance + asymptotic OS2 (`subsequential_limit_preserves_E1`, `spectral_subsequential_limit_preserves_E0_E1_E2_E3`)**: proves that continuum spectral-truncation families obeying `E0, E1, E3` and vanishing RP defect $\varepsilon_m \to 0$ (matching `pauli_villars_ghost_rp_defect_vanishes` and `spectralPathExpectation_isometry_invariant`) yield continuum limits satisfying `E0 ∧ E1 ∧ E2 ∧ E3` with zero hypercubic symmetry breaking, alongside `quartic_ym_ursell_cumulant_neg` ($U_4(\lambda) < 0$).
   - **IR mass gap (`ym4D_strong_coupling_dobrushin_gap`, `schwinger_reconstructMassGap_from_dobrushin_rg`, `subsequential_limit_preserves_exp_clustering`)**: proves volume-independent Dobrushin exponential decay with mass gap $-\log(36\beta) > 0$ throughout $0 < \beta < 1/36$ (from 4D 18-neighbor coordination + $2\beta$ Mayer bound), and connects `GoldenMultiscaleRGBridge` + `os_prefactor_stripping_clustering` directly to `Schwinger.PosBorchers V` without assuming unit-prefactor clustering or contractivity.

4. **Osterwalder–Schrader II complex-analytic Wick rotation & tempered `W2` boundary values ([`OSAnalyticContinuation`](../PhysicsTree/Gauge/OSAnalyticContinuation.lean)).** Formalizes the complex-analytic Laplace–Wick continuation and distributional `W2` transfer unconditionally:
   - **General right-half-plane Wick-Laplace holomorphicity (`wickLaplace_hasDerivAt`, `wickLaplace_differentiableOn`, `wickLaplace_euclidean_eq`, `wickLaplace_minkowski_boundary`)**: complex differentiability on $\{z \in \mathbb{C} : \operatorname{Re} z > 0\}$ with exact Euclidean restriction and Minkowski boundary limit as $\tau \to 0^+$.
   - **Asymptotically-free Källén–Lehmann analytic continuation (`klAFWick_differentiableOn`, `klAFWick_euclidean_eq`, `klAFMeasure_hasTemperateGrowth`, `klAFWightmanDist_W2`)**: extends `klAFKernel g` holomorphically to $\{z : \operatorname{Re} z > 0\}$ and proves its spectral measure has `Measure.HasTemperateGrowth`, yielding a genuine tempered Minkowski distribution `klAFWightmanDist g : 𝓢(ℝ, ℂ) →L[ℂ] ℂ` with exact `W2` spectrum support on $[\Delta_\sigma(g), \infty)$.
   - **Full $n$-point multivariable forward-tube Wick rotation (`tubeWickMulti_differentiableOn_coord`, `tubeWickMulti_minkowski_boundary`, `temperedSpectralDist_W2`)**: holomorphicity in every complex time coordinate on the forward tube, exact $\tau \to 0^+$ Minkowski boundary limit, and exact `W2` forward light-cone spectrum support on `Wightman.Test n →L[ℂ] ℂ` for every temperate spectral measure supported on `Wightman.allowedMomenta`.

5. **Full Streater–Wightman Reconstruction Theorem from W0–W6 ([`WightmanReconstruction`](../PhysicsTree/Gauge/WightmanReconstruction.lean)).** Given ANY `Wightman.Satisfies D W` (`W0–W6`), proves unconditionally:
   - Complete physical Hilbert space `WightmanHilbert hW`, exact `WordGram` converse (`wightman_wordGram`), and unit vacuum `wightmanVacuum_norm_one` (`W0, W4`).
   - Unitary Poincaré representation `poincareRep hW a L` satisfying the exact $\mathbb{R}^4 \rtimes \mathcal{L}_+^\uparrow$ group law (`poincareRep_one`, `poincareRep_mul`, `poincareRep_inv_left`, `poincareRep_inner`, `poincareRep_vacuum`) (`W1`).
   - Dense Poincaré-invariant quotient domain `wightmanDomain hW` (`wightmanDomain_dense`, `wightmanDomain_poincare_invariant`) and genuine smeared linear field operators `fieldOp hW v f` (well-defined via null-space invariance `leftFieldAct_null_invariant`) obeying exact Hermiticity (`fieldOp_hermitian`, `W3`), Poincaré covariance (`fieldOp_poincare_covariant`, `W1`), exact $n$-point vacuum expectation reproduction (`fieldOp_vacuum_expectation`), and spacelike microcausality `[Φ(v, f), Φ(w, g)] = 0` (`fieldOp_microcausal`, `W5`).
   - Weak cluster convergence on all of `WightmanHilbert hW` (`cluster_convergence`) and **uniqueness of the translation-invariant vacuum** (`wightmanVacuum_unique`: `∀ a, U(a, 1) ψ = ψ → ψ = ⟪Ω, ψ⟫ • Ω`) (`W6`).

6. **Genuine 4D Non-Abelian $SU(N)$ Edge Theorems: Center Symmetry, $SU(2)$ $U_4 = -1/16$, Peierls Large-Field Bounds & Balaban Free-Energy Density ([`YangMills4DNonAbelianEdge`](../PhysicsTree/Gauge/YangMills4DNonAbelianEdge.lean)).** Working directly on `LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)` with Mathlib's product Haar measure `latticeHaarMeasure4D`, proves unconditionally right up to the Clay Millennium edge:
   - **Exact 4D $\mathbb{Z}_N$ center symmetry & unbroken Polyakov confinement at all couplings (`su2_nonabelian`, `ym4D_polyakov_loop_vanishes_all_couplings`)**: constructs `centerMat N = exp(2π i / N) • I ∈ Z(SU(N))`, proves invariance of every plaquette holonomy, the full 4D Wilson action, and `latticeHaarMeasure4D` under timeslice center flips `centerFlip4D`, and proves $\langle P_L(\vec{x})\rangle_{L, SU(N), \beta} = 0$ for **all** $L \ge 1$, **all** $N \ge 2$, and **all** $\beta \in \mathbb{R}$ (arbitrarily strong or arbitrarily weak $\beta \to +\infty$).
   - **Exact non-Gaussianity $U_4 = -1/16 < 0$ on the genuine 4D $SU(2)$ Wilson lattice (`su2_haar_moments_and_ursell4`, `latticeHaarMeasure4D_single_plaquette_integral`, `ym4D_su2_plaquette_ursell4_zero`, `ym4D_su2_plaquette_ursell4_neg_near_zero`)**: from left-invariance of `compactHaarProb SU(2)` under 6 explicit unit quaternions, proves $\int x_0 = 0$, $\int x_0^2 = 1/4$, $\int x_0^4 = 1/8$, hence $U_4 = -1/16 < 0$; via Fubini + right-invariance, lifts this to any gauge-invariant plaquette character $P_{x,\mu,\nu}(U) = \frac{1}{2}\operatorname{Tr}(U_\square)$ on every 4D torus $L \ge 2$ ($\mu \neq \nu$), proving $U_4(\beta = 0) = -1/16$ AND $\exists \beta_0 > 0,\, \forall |\beta| < \beta_0,\, \operatorname{Re}(U_4(\beta)) < 0 \land U_4(\beta) \neq 0$ (genuine interacting 4D non-abelian lattice non-Gaussianity).
   - **Unconditional small-field Haar positivity & 4D Peierls large-field suppression (`smallFieldRegion_haar_pos`, `ymPartition4D_ge_exp_neg_mean_action`, `ymPartition4D_ge_small_field_ball`, `ym4D_large_field_peierls_bound_unconditional`)**: proves $\mu_{\mathrm{Haar}}(\Omega_{\mathrm{small}}(\varepsilon)) > 0$ unconditionally for every $\varepsilon > 0$ via per-link Haar balls, and proves $P_{L, D, \beta}(A) \le e^{-\beta(E_0 - 16 L^4 \varepsilon)}\,\mu(A)/\mu(\Omega_{\mathrm{small}}(\varepsilon))$ for every measurable large-field event $A$ with $S_W \ge E_0$ on $A$.
   - **Volume-uniform 4D Balaban free-energy density, sharp $SU(N)$ Jensen bound, convexity (specific heat positivity), & action monotonicity (`freeEnergyDensity4D_uniform_balaban_bounds`, `suN_haar_trace_zero`, `ym4D_suN_mean_action_eq`, `ym4D_suN_freeEnergyDensity_jensen_bound`, `ym4D_freeEnergyDensity_convex`, `ym4D_mean_action_antitone`, `ym4D_suN_mean_action_bounds`)**: for $f_{L, D}(\beta) := \frac{1}{16 L^4}\log Z_{L, D, \beta}$, proves that for every $\varepsilon > 0$ there exists $c \ge 0$ **independent of $L$ and $\beta$** such that $-\beta\varepsilon - c \le f_{L, D}(\beta) \le 0$ for all $L \ge 1, \beta \ge 0$; proves exact 4D $SU(N)$ Haar mean action $\int S_W\,d\mu = 12 L^4$ ($L \ge 2, N \ge 2$) yielding the sharp volume-independent Jensen bound $-\frac{3}{4}\beta \le f_{L, SU(N)}(\beta) \le 0$; proves exact convexity `ConvexOn ℝ Set.univ (freeEnergyDensity4D L D)` via Hölder's inequality; and proves monotonic ordering $\beta_1 \le \beta_2 \implies \langle S_W\rangle_{\beta_2} \le \langle S_W\rangle_{\beta_1}$ with $0 \le \langle S_W\rangle_{L, SU(N), \beta} \le 12 L^4$ for all $\beta \ge 0$.

7. **Route-Agnostic Clay Continuum Frontier & 4D Massive Källén–Lehmann / Gaussian Benchmarks ([`RouteAgnosticClayFrontier`](../PhysicsTree/Gauge/RouteAgnosticClayFrontier.lean)).** Decouples the Jaffe–Witten §4 continuum target from any single constructive method and isolates the exact missing piece of the top-down continuum route:
   - **Route-agnostic target (`ContinuumClayFrontier`, `WightmanHasMassGap`)**: defines the Lorentz-invariant massive forward hyperboloid `futureMass Δ p := Δ ≤ p 0 ∧ Δ² ≤ q p` (`futureMass_lorentz_iff`, `futureMass_add`), the exact `n`-point Minkowski mass-gap predicate `WightmanHasMassGap W Δ` (`→ W2`), and `ContinuumClayFrontier g V R_rep L_rep` requiring **no** lattice sequence `S_seq`. Proves **both** routes reduce to it: Route A (bottom-up Wilson lattice `ofLatticeFrontier`) and Route B (top-down continuum / spectral-action limit `ofTopDownSpectralLimit` with vanishing RP defect $\varepsilon_m \to 0$ and zero lattice `lat_E2`), and proves `reconstructFullQFT` and `no_gaussian_in_clay_frontier`.
   - **Complete non-vacuity benchmark (`vacFamily_satisfiesOS`, `vacFamily_wightman_and_gap`, `wightman_axioms_nonvacuous_and_reconstructs`)**: proves general `SchwartzMap` closure (`schwartzProdTensor`, `schwartzStarTensor`, `schwartzThetaStarTensor`, `schwartzAffinePullback`, `schwartzSlice`) and proves that `vacFamily` satisfies **all** 6 OS axioms (`SatisfiesOS`), **all** 7 Wightman axioms (`Wightman.Satisfies`), and `WightmanHasMassGap` for all $\Delta > 0$ — proving consistency of the entire axiomatic & reconstruction pipeline while being Gaussian (`¬ IsInteracting4`).
   - **Nontrivial 4D massive Euclidean & Minkowski Källén–Lehmann Gaussian benchmarks (`gaussian4DMassiveSchwinger_benchmark`, `klAFGaussianWightman_benchmark`, `topDown_missing_piece_theorem`)**: lifts the exact `SigmaKallenLehmannAF` density `afSpectralDensity g` to the 4D massive forward hyperboloid `klAFMeasure4D g` (`SO⁺(1,3)`-invariant, supported on `futureMass (Δ_σ g)`, `HasTemperateGrowth`, strictly positive) and builds via a polymorphic `PerfectMatching n` Wick engine BOTH the 4D Euclidean massive field `gaussian4DMassiveSchwinger (Δ_σ g)` (`E0, E1, E3`, strict 2-point positivity, `IsGaussian4`) and the 4D Minkowski field `klAFGaussianWightman g hg` (`W0, W1, W2, W3`, **`WightmanHasMassGap` at $\Delta_\sigma(g)$ for all $n \in \mathbb{N}$**, strict 2-point positivity, AND `IsGaussian4` / $U_4 = 0$). Contrasted against 4D `SU(2)` lattice $U_4(\beta) < 0$, `topDown_missing_piece_theorem` proves that **no Gaussian/Wick extension of a 2-point Källén–Lehmann kernel can inhabit `ContinuumClayFrontier`**, isolating **4D continuum interacting non-Gaussian gauge dynamics (`IsInteracting4`, multi-degree `E2/W4`, `E0'`, and Yang–Mills OPE/Ward equations)** as the exact missing piece of the top-down route.

8. **Breaking the Continuum 4D $U_4 = 0$ Barrier (`compositeSqWightman`, `:\!\phi(x)^2\!:`), the $U_4$ Sign Dichotomy, & Exact 4D Non-Abelian Yang–Mills Differential Geometry ([`ContinuumCompositeNonGaussian4D`](../PhysicsTree/Gauge/ContinuumCompositeNonGaussian4D.lean)).** Directly attacks the top-down missing piece isolated by `topDown_missing_piece_theorem` via two unconditional pillars:
   - **Pillar A — Genuine continuum 4D non-Gaussianity with doubled mass gap (`compositeSqWightman_master`)**: constructs the full $n$-point continuum 4D Minkowski composite field $O(x) = :\!\phi(x)^2\!:$ directly from `klAFMeasure4D g` via loop-free Wick matchings `CompositeMatching n`. Via the forward-cone cut bound (`forwardCone_edge_norm_le`: $\|p_e\| \le 2n\|\mathrm{compositeEmbed}\,\pi\,p\|$), proves all-order `Measure.HasTemperateGrowth` with **zero UV subtractions** (`compositeMeasure_hasTemperateGrowth`). Via the graph handshaking lemma (`compositeCut_card_even`) and exact hyperboloid mass addition (`futureMass_add_exact`), proves for **all** $n \in \mathbb{N}$: `W0`, full 4D Poincaré covariance `W1`, `W2`, **`WightmanHasMassGap` at doubled gap $2\Delta_\sigma(g)$**, Hermiticity `W3`, normal ordering $W_1 = 0$, and strict 2-point positivity. Partitioning the 60 matchings of `CompositeMatching 4` into the 12 disconnected $2+2$ matchings (which cancel $W_2(01)W_2(23)+W_2(02)W_2(13)+W_2(03)W_2(12)$ identically in `compositeSqFamily_ursell4_eq_connected`) plus the 48 connected 4D 1-loop box graphs `conn4`, proves **`Schwinger.IsInteracting4 (compositeSqWightman g hg)` (`U₄ > 0`, `¬ IsGaussian4`)** on explicit `ContDiffBump` Schwartz tests!
   - **Pillar B — Exact $U_4$ sign dichotomy, 4D non-abelian $SU(N)$ differential geometry, & upgraded `TrueYMContinuumClayFrontier`**: proves `compositeSqWightman_obstructs_negative_quartic` ($0 \le \operatorname{Re}(U_4)$ for `compositeSqWightman` on every quartet of nonnegative momentum tests), sharply separating free composite squares ($U_4 > 0$) from genuine non-abelian Yang–Mills ($U_4 < 0$ on 4D $SU(2)$ lattice and quartic $[A_\mu, A_\nu]^2$ vertices). On smooth continuum non-abelian connections $A_\mu : \mathbb{R}^4 \to M_N(\mathbb{C})$, proves unconditionally entrywise non-abelian Leibniz & Schwarz symmetry (`partialDeriv_mul`, `partialDeriv_comm`), exact gauge covariance `ymCurvature_gauge_covariant` ($F_{\mu\nu}(A^g) = g F_{\mu\nu}(A) g^{-1}$), exact gauge invariance of the 4D Yang–Mills action density `ymActionDensity_gauge_invariant` ($\operatorname{Tr}(F_{\mu\nu}(A^g)^2) = \operatorname{Tr}(F_{\mu\nu}(A)^2)$), and the exact non-abelian Bianchi identity `ymBianchi_identity` ($D_\lambda F_{\mu\nu} + D_\mu F_{\nu\lambda} + D_\nu F_{\lambda\mu} = 0$). Upgrades `ContinuumClayFrontier` to `TrueYMContinuumClayFrontier` by requiring a strictly negative same-field connected quartic witness ($\operatorname{Re}(U_4) < 0$), ruling out both Gaussian fields ($U_4 = 0$) and free composite squares ($U_4 \ge 0$).

9. **Master Unification, Trichotomy Separation & 4D Continuum Quartic Non-Abelian Dressing ([`YangMillsMasterClosure`](../PhysicsTree/Gauge/YangMillsMasterClosure.lean)).** Glues the entire continuum & lattice architecture into a single top-level closure module and pushes the top-down route past the `0 ≤ Re(U₄)` free-composite barrier:
   - **Master unification & strict trichotomy (`UnifiedSigmaYMArchitecture`, `yang_mills_master_closure`, `trueYM_reconstructFullQFT_and_separate`, `trueYM_W_ne_compositeSqWightman`)**: bundles all five unconditional pillars — (a) classical 4D non-abelian Yang–Mills geometry, (b) 4D Minkowski AF Källén–Lehmann Gaussian benchmark ($U_4 = 0$), (c) 4D continuum composite Wick-square `:φ²:` benchmark ($\operatorname{Re}(U_4) > 0$), (d) both negative obstruction theorems (strengthened to **every** scalar label $v_0 \in \mathbb{R}$ in `compositeSqWightman_obstructs_same_field_negative_quartic`), and (e) 4D $SU(2)$ lattice $U_4 = -1/16 < 0$ & unbroken Polyakov confinement — directly alongside `TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction` (`WightmanHilbert`, `poincareRep`, `fieldOp`, vacuum uniqueness, `WightmanHasMassGap`, Hamiltonian gap $\Delta > 0$, `¬ IsGaussian4 F.S`, `¬ IsGaussian4 F.W`, and `F.W ≠ compositeSqWightman g hg`).
   - **4D continuum quartic non-abelian dressing clearing `Re(U₄) ≥ 0` (`quarticDressedSchwinger4D_master`, `quarticDressedWightman4D_master`)**: couples `quarticYMUrsell4 lam < 0` (`SpectralBosonicMeasure.lean`) to 4D massive propagators at $\Delta_\sigma(g) > 0$ via momentum-conserving 4-point local contact vertices:
     1. UV-regulated 4D Euclidean hierarchy `quarticDressedSchwinger4D g hg lam hΛ` proves unconditionally `E0`, continuous 4D `E(4) = ℝ⁴ ⋊ SO(4)` covariance `E1`, full `S_n` permutation symmetry `E3`, strict 2-point positivity, and **strictly negative connected quartic cumulant $\operatorname{Re}(U_4^{(\lambda)}) < 0$** (`IsInteracting4 ∧ ¬ IsGaussian4`).
     2. 4D Minkowski AF hierarchy `quarticDressedWightman4D g hg lam` (built directly from `klAFMeasure4D g`) proves unconditionally `W0`, full 4D Poincaré covariance `W1`, `W2`, **`WightmanHasMassGap` at $\Delta_\sigma(g)$**, Hermiticity `W3`, strict 2-point positivity, and **strictly negative same-field quartic cumulant $\operatorname{Re}(U_4^{(\lambda)}) < 0$** on nonnegative momentum tests — strictly clearing `compositeSqWightman_obstructs_negative_quartic`.
   - **Exact isolation of remaining non-perturbative estimates (`QuarticDressedFrontierExtension` → `toTrueYMFrontier`)**: packages the exact remaining UV-removal obligations (uniform `E0'` factorial bounds, all-$n$ mixed-degree `E2`/`W4` reflection positivity, `E4`/`W5`/`W6`, and persistence of $\operatorname{Re}(U_4) < 0$ as $\Lambda \to \infty$) and proves unconditionally that supplying them produces an inhabitant of `TrueYMContinuumClayFrontier` → `WightmanReconstruction`.

## 7. Yang–Mills identification and remaining Clay Millennium frontier

The [repository proposition](./CLAY.md) quantifies over valid Cartan labels, not global forms of compact groups. `SigmaTower.same_witness` constructs an `OfficialJaffeWittenClayAt` with the exact tower projections **and** the negative reflected test. `ContinuumYangMillsOSData` does not require its profile or four-point function to come from its OS pairing. `WightmanYangMillsMassGap` does not require local fields, four-momentum or a Poincaré representation. A kernel check of that proposition therefore cannot certify the external problem.

[`TrueYMContinuumClayFrontier`](../PhysicsTree/Gauge/ContinuumCompositeNonGaussian4D.lean) (upgrading [`ContinuumClayFrontier`](../PhysicsTree/Gauge/RouteAgnosticClayFrontier.lean) with a strictly negative connected quartic witness $\operatorname{Re}(U_4) < 0$ to rule out both Gaussian fields $U_4 = 0$ and free composite squares $:\!\phi^2\!:$ with $U_4 \ge 0$) decouples the Jaffe–Witten §4 continuum target from any single constructive method (requiring `SatisfiesOS`, `IsInteracting4`, `Wightman.Satisfies`, `WightmanHasMassGap` at $\Delta > 0$, and negative quartic witness, with no lattice sequence `S_seq`), while [`YM4DContinuumFrontier`](../PhysicsTree/Gauge/YangMillsEuclideanHierarchy.lean) specializes it to the bottom-up Wilson lattice route. Both routes feed into `ContinuumClayFrontier` (`ofLatticeFrontier` and `ofTopDownSpectralLimit`), and **constructing an inhabitant of `TrueYMContinuumClayFrontier` for a compact simple non-abelian gauge group such as $SU(2)$ or $SU(3)$ remains the open Clay Millennium Problem.** The exact remaining analytical obligations depend on which route is taken:

- **Route A (Bottom-Up Wilson Lattice / Seiler Limit → `YM4DContinuumFrontier` → `ContinuumClayFrontier`):**
  1. **UV stability for renormalized local composite fields (`E0Prime`):** bare Wilson loops satisfy `‖⟨∏ W_γ⟩‖ ≤ 1` uniformly and free-energy density satisfies $-\beta\varepsilon - c \le f_{L, D}(\beta) \le 0$ uniformly in $L$, but proving uniform Schwartz seminorm bounds and factorial growth for **renormalized** local gauge-invariant fields (e.g. $Z(a,\beta)(F_{\mu\nu}^a F^{a\mu\nu} - \langle F^2\rangle)$) as $(a,\beta)\to(0^+,\infty)$ in 4D $SU(N)$ is the Balaban UV stability problem.
  2. **Global UV-to-IR RG crossover (connecting $\beta\to\infty$ to $\gamma_{\rm IR}<1$):** strong-coupling Dobrushin decay holds unconditionally for $0<\beta<1/36$ (`ym4D_strong_coupling_dobrushin_gap`), and `schwinger_reconstructMassGap_from_dobrushin_rg` derives the continuum mass gap from any coarse-grained IR contraction $\gamma_{\rm IR}<1$, but proving that coarse-graining the bare 4D $SU(N)$ theory from the weak-coupling scaling window $\beta(a)=2b_0\log(1/(a\Lambda_{\rm YM}))\to\infty$ actually lands inside the IR Dobrushin ball $\gamma_{\rm IR}<1$ without a deconfining phase transition is open.
  3. **Scaling-limit $O(4)$ restoration & non-triviality ($U_4 < 0$):** finite-volume 4D $SU(2)$ satisfies $U_4(\beta) < 0$ on $|\beta| < \beta_0$ (`ym4D_su2_plaquette_ursell4_neg_near_zero`), but keeping $\|U_4^{(k)}\| \ge c > 0$ (and $\operatorname{Re}(U_4) < 0$) while restoring full continuous $SO(4)$ as $(a, \beta) \to (0^+, \infty)$ remains open.
- **Route B (Top-Down Continuum / Spectral-Action Construction → `ofTopDownSpectralLimit` → `TrueYMContinuumClayFrontier`):**
  1. **Genuine 4D continuum *dynamical* non-Gaussianity ($\operatorname{Re}(U_4) < 0$) & quantized non-abelian Yang–Mills dynamics:** `compositeSqWightman` breaks the $U_4 = 0$ barrier in genuine continuum 4D Minkowski space (achieving `W0–W3`, `WightmanHasMassGap` at $2\Delta_\sigma(g)$, and `IsInteracting4` with $U_4 > 0$ via 1-loop box graphs), and `ContinuumCompositeNonGaussian4D.lean` proves exact continuum 4D $SU(N)$ curvature covariance, action invariance, and Bianchi identities; however, `compositeSqWightman_obstructs_negative_quartic` proves that free composite squares always satisfy $\operatorname{Re}(U_4) \ge 0$ on nonnegative momentum tests. Quantizing the nonlinear $[A_\mu, A_\nu]^2$ non-abelian Yang–Mills interaction in 4D continuum to produce an interacting $n$-point gauge hierarchy with $\operatorname{Re}(U_4) < 0$ (and perturbative Yang–Mills OPE / Ward identities for every compact simple $G$) is the sharpened top-down missing piece.
  2. **Multi-degree interacting `E2`/`W4` positivity, UV renormalization (`E0'`), and interacting spectral gap:** proving full mixed-degree reflection positivity (or vanishing continuum RP defect $\varepsilon_m \to 0$ as $\Lambda \to \infty$ for interacting 4D $SU(N)$), uniform UV bounds `E0'`, and that the *interacting* continuum Hamiltonian (with non-commuting nonlinear gauge potentials) retains `WightmanHasMassGap` at $\Delta > 0$.
- **Common analytic bridge (OS II converse):** `OSAnalyticContinuation.lean` proves right-half-plane / multivariable forward-tube holomorphicity, Minkowski boundary convergence, and exact `W2` from positive-energy spectral measures; deriving the full `W0–W6` hierarchy (including Bargmann–Hall–Wightman `W1` and Jost-point `W5`) directly from `SatisfiesOS` alone is the classical Osterwalder–Schrader II theorem (1975).

## 8. The proposed recurrence across physical scales

The motivating example is **void → distinction → dark energy → φ-channel potential → dark matter (lattice weight) → vacuum energy → particles → baryonic mass → planet → star → black hole → new universal epoch**.

This example has **twelve positions**. If the last position becomes the starting point for another shell, what looks like a whole at one resolution can be a constituent at the next. Twelve positions admit $12^2=144$ ordered pairs including self-pairs. That count does not supply 144 physical transitions or identify the positions with the nine affine nodes. The parallel with plant growth and stellar structure is a proposed analogy, not a time ordering implied by the substitution or by Yang–Mills theory.

What repeats mathematically is precise: the same rule for adding levels, the same normalized weighting at each branch, and the same bound independent of depth. The [catalogue](../PhysicsTree/Core/BlindParticles.lean) gives leading addresses $(-4,2),(2,-3),(-3,-2)$ for $\Omega_\Lambda,\Omega_c,\Omega_b$ respectively. These are neither transition probabilities nor a demonstration that lattice weight gravitates as dark matter. Dark energy and vacuum energy can describe the same contribution in a cosmological-constant model; separate stages would need separate definitions. The [gravity module](../PhysicsTree/Spacetime/Gravity.lean) checks a specified lapse and horizons at $GM=\ell$, not stellar collapse or the birth of another epoch. None of these interpretations is used as a premise in the gap proof.

## Verification

From `lean-foundation` with the pinned Lean 4.36 toolchain:

```sh
lake build PhysicsTree.Core.SigmaShellBinding
lake build PhysicsTree.Gauge.SigmaMcKaySpectralGap
lake build PhysicsTree.Gauge.SigmaHomogenizedDynamics
lake build PhysicsTree.Gauge.SigmaRelativisticDispersion
lake build PhysicsTree.Gauge.SigmaKallenLehmannAF
lake build PhysicsTree.Gauge.YangMills4DLatticeOS
lake build PhysicsTree.Gauge.YangMillsEuclideanHierarchy
lake build PhysicsTree.Gauge.YangMills4DUVIRBridge
lake build PhysicsTree.Gauge.OSAnalyticContinuation
lake build PhysicsTree.Gauge.WightmanReconstruction
lake build PhysicsTree.Gauge.YangMills4DNonAbelianEdge
lake build PhysicsTree.Gauge.RouteAgnosticClayFrontier
lake build PhysicsTree.Gauge.ContinuumCompositeNonGaussian4D
lake build PhysicsTree.Gauge.YangMillsMasterClosure
lake build PhysicsTree.Gauge.SigmaContinuumWightman
lake build PhysicsTree
```

The core theorem has a zero-axiom guard. The joint theorem has a guard for `propext`, `Classical.choice`, `Quot.sound`. Those checks cover the stated mathematical implications, not the missing physical hypotheses. The finite `2I` connection branch can be checked separately with `lake build PhysicsTree.Gauge.DescentConnection PhysicsTree.Gauge.SuperClay`; its `plaquetteHolonomy` and the Wilson branch's declaration share a name.
