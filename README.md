# Lean 4 formalization of *Complemented von Neumann algebras are injective*

Every numbered statement of the paper is stated and proved in Lean, using only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

The statements are in `BoundedProjection/Main.lean`, in the namespace `BoundedProjection.Main`, and are numbered as in the paper. A projection from $A$ onto $M$ is a linear map $A\to M$ that is the identity on $M$. For a probability measure $\mu$ on the unitary group $\mathcal U(M)$, a map $\Phi\colon A\to M$ is $\mu$-harmonic if $\Phi(x)=\int\Phi(xu)u^\ast\thinspace d\mu(u)$ for all $x\in A$. The normal part of a functional $\psi$ on $M$ is written $\psi_n$.

| Paper | Statement | Lean |
|---|---|---|
| Theorem 1.1 | if a von Neumann algebra $M$ is a C\*-subalgebra of a C\*-algebra $A$ and there is a bounded projection from $A$ onto $M$, then there is a projection from $A$ onto $M$ of norm at most one | `theorem_1_1` |
| Corollary 1.2 | a von Neumann algebra $M\subset B(H)$ is complemented in $B(H)$, that is, the range of a bounded projection from $B(H)$, if and only if it is injective | `corollary_1_2` |
| Corollary 1.2 | if $H\ne0$, the projection constant of $M$ in $B(H)$ is $1$ when $M$ is injective and $\infty$ otherwise | `corollary_1_2_projectionConstant` |
| Corollary 1.3 | for a discrete group $G$, the group von Neumann algebra $L(G)$ is complemented in $B(\ell^2G)$ if and only if $G$ is amenable | `corollary_1_3` |
| Theorem 2.1 | if $M$ is of type $\mathrm{II}_ 1$ with separable predual and $\tau$ is a faithful normal tracial state on $M$, there is a countably supported probability measure $\mu$ on $\mathcal U(M)$ such that every bounded linear map $T\colon M\to M$ that is $\mu$-harmonic and continuous on bounded sets for the $2$-norm $\Vert a\Vert_2=\tau(a^\ast a)^{1/2}$ satisfies $T(a)=T(1)a$ | `theorem_2_1` |
| Lemma 2.2 | if $\mu$ is a countably supported probability measure on $\mathcal U(M)$ and $P$ is a bounded projection from $A$ onto $M$, there is a $\mu$-harmonic projection $\bar P$ from $A$ onto $M$ with $\Vert\bar P\Vert\le\Vert P\Vert$, and $\bar P$ is left $M$-modular if $P$ is | `lemma_2_2` |
| Example 2.3 | for $M_0$ of type $\mathrm{II}_ 1$ with a faithful normal tracial state, $A=M_0\oplus M_0$, and its diagonal $M$, identified with $M_0$, there is a state $\varphi$ on $M_0$ such that $P(y_1,y_2)=y_1+\varphi(y_2-y_1)1$ is a projection from $A$ onto $M$ of norm at most $3$, and for $x=(0,1)$ the map $a\mapsto P(xa)$ is not continuous on the unit ball of $M$ for the $2$-norm | `example_2_3` |
| Lemma 3.1 | if $\mu$ is as in Theorem 2.1 and $\bar P$ is a $\mu$-harmonic projection from $A$ onto $M$, then for each $x\in A$ the equations $\omega(R(x))=\big(\omega(\bar P(x\thinspace\cdot\thinspace))\big)_ n(1)$, $\omega\in M_\ast$, determine a unique $R(x)\in M$, and $R$ is a right $M$-modular projection with $\Vert R\Vert\le\Vert\bar P\Vert$, which is left $M$-modular if $\bar P$ is | `lemma_3_1` |
| Proposition 3.2 | if $M$ is of type $\mathrm{II}_ 1$ with separable predual and $P$ is a bounded projection from $A$ onto $M$, there is an $M$-bimodular projection $Q$ from $A$ onto $M$ with $\Vert Q\Vert_{\mathrm{cb}}\le\Vert P\Vert$ | `proposition_3_2` |
| Theorem 3.3 | if $A$ is unital, $1_A\in M$, and there is a completely bounded projection from $A$ onto $M$, then there is a projection from $A$ onto $M$ of norm at most one, which is a conditional expectation when $M\ne0$ | `theorem_3_3` |

In Lean, a von Neumann algebra is a `WStarAlgebra`, a C\*-algebra with a Banach predual. The inclusion of $M$ in $A$ is a \*-homomorphism `ι : M →⋆ₙₐ[ℂ] A`, where $A$ may be non-unital, and a projection is a continuous linear map `P : A →L[ℂ] M` with `P (ι m) = m` for all `m`. In Sections 2 and 3, where $A$ is unital and $1_A\in M$, the inclusion is a unital \*-homomorphism `ι : M →⋆ₐ[ℂ] A`. A countably supported probability measure $\mu=\sum_k w_k\delta_{u_k}$ on $\mathcal U(M)$ is given by weights `w : ℕ → ℝ` and unitaries `u : ℕ → unitary M`.

## Definitions

The definitions used in the statements are in the following files.

| File | Definitions |
|---|---|
| `Basic/WStar.lean` | a chosen predual, `Predual`; the weak\* topology it defines, `weakStar`; normal maps and normal functionals |
| `Basic/Defs.lean` | finite, properly infinite, type I and type $\mathrm{II}_ 1$ algebras; separable predual; faithful normal tracial states, the $2$-norm `l2norm`, and continuity on bounded sets for it, `L2ContOnBounded`; the conclusion of Theorem 2.1, `LiouvilleProperty`; complete boundedness, `CBBound`; injectivity, `IsInjectiveCStar`, defined by the extension property for completely positive maps |
| `Basic/Group.lean` | $\ell^2(G)$, `L2G G`; the left and right regular representations; $L(G)=\lambda(G)''$, `groupVNA G`; amenability, `IsAmenableGroup`, defined by a left-invariant mean on $\ell^\infty(G)$ |
| `Section1/Cor12.lean` | the projection constant, `projectionConstant` |
| `Section2/Lemma22.lean` | $\mu$-harmonic maps, `IsHarmonic`, and the averaging operator $D$ of Section 2, `operator` |
| `Section2/Example23.lean` | the projection of Example 2.3, `exampleProjection` |
| `Section3/NormalPart.lean` | the normal part $\psi\mapsto\psi_n$, `normalPart` |
| `Section3/Lemma31.lean` | the maps $a\mapsto P(xa)$, `rightMulMap` |

## Results from the literature

The results that the paper quotes from the literature are proved in the following files under `BoundedProjection/Literature/`.

| Paper | Lean | Source | File |
|---|---|---|---|
| Theorem 2.1 | `exists_liouville_measure` | OpenAI, *Vanishing of higher bounded Hochschild cohomology* (2026), Theorems 2.1 and 3.3 | `Liouville.lean` |
| Theorem 3.3 | `contractive_of_cbProjection` | Christensen–Sinclair, Proc. London Math. Soc. 71 (1995), Theorem 5.1 | `CBProjection.lean`, `CS95/` |
| Section 3, equation (3.1) | `exists_normalPart` | Takesaki, Tôhoku Math. J. 10 (1958), Theorem 3; Blackadar, *Operator Algebras* (2006), III.5.2 | `NormalPart.lean` |
| Lemma 3.1 | `normal_l2ContOnBounded` | Akemann, Trans. Amer. Math. Soc. 126 (1967), Corollary III.10; Blackadar III.2.5.21–22 | `Liouville.lean` |
| Sections 2 and 3 | `weakStar_continuous_mul_left`, `weakStar_continuous_mul_right` | Sakai's theorem; Blackadar III.2.4 | `WStar.lean` |
| Section 2 | `exists_trace_of_typeII₁` | Blackadar III.2.5.8 | `Traces.lean` |
| Section 4 | `finite_properlyInfinite_decomposition` | Blackadar III.1.4.1 | `Decomposition.lean` |
| Section 4.1 | `typeI_typeII₁_decomposition` | Blackadar III.1.4.6–7 | `Decomposition.lean` |
| Section 4.1 | `contractive_of_finite_typeI` | Blackadar IV.2.2.10 and IV.2.1.3 | `TypeI.lean` |
| Section 4.1 | `tracial_approximation` | Section 4.1, with Blackadar III.4.7.8 | `Traces.lean` |
| Section 4.1 | `traced_decomposition` | Section 4.1, with Blackadar III.2.5.7 | `Traces.lean` |
| Section 4.2 | `exists_cuntz_pair` | Blackadar III.1.3.5 | `Decomposition.lean` |
| Example 2.3 | `exists_proper_subprojection` | Blackadar III.1.8 | `Decomposition.lean` |
| Corollary 1.2 | `vonNeumannAlgebra_wstar` | Blackadar III.2.4 | `Concrete.lean` |
| Corollary 1.2 | `injective_of_contractive_projection` | Hakeda–Tomiyama, Tôhoku Math. J. 19 (1967), Theorem 2.7; Blackadar IV.2.1.4 | `Concrete.lean` |
| Corollary 1.3 | `tomiyama` | Tomiyama, Proc. Japan Acad. 33 (1957); Blackadar II.6.10.2 | `Concrete.lean` |
| Corollary 1.3 | `commutant_rightRegular_subset` | Kadison–Ringrose, *Fundamentals of the Theory of Operator Algebras II*, Theorem 6.7.2 | `Concrete.lean` |

## Build

Lean 4.34.1 and Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, pinned by `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axioms of every statement in the Results table.

## Layout

| Directory | Contents |
|---|---|
| `BoundedProjection/Basic/` | The predual and the weak\* topology, the definitions, the regular representations, row and column norms, and cluster points of bounded maps |
| `BoundedProjection/Section1/` | Corollaries 1.2 and 1.3 |
| `BoundedProjection/Section2/` | The reduction to a unital inclusion, Lemma 2.2 and Example 2.3 |
| `BoundedProjection/Section3/` | Normal parts, Lemma 3.1 and Proposition 3.2 |
| `BoundedProjection/Section4/` | Central summands, finite and properly infinite algebras, and Theorem 1.1 |
| `BoundedProjection/Literature/` | The results quoted from the literature |
| `third_party/openai-math/` | Modules of OpenAI's Lean library |

## License

MIT; see `LICENSE`. The files under `third_party/openai-math/` are taken unchanged from [openai/math](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean) at commit `fd4aeeb` and are under the Apache License 2.0; see `third_party/openai-math/LICENSE`.
