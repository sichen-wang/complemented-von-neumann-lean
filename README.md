# Lean 4 formalization of *Complemented von Neumann algebras are injective*

Every numbered statement of the paper is stated in Lean. Theorems 2.1 and 3.3, which the paper quotes from the literature, are axioms. All other statements are proved without `sorry`. Besides Lean's three standard axioms, the proofs use eighteen results from the literature, stated as axioms in `BoundedProjection/Axioms.lean`.

## Results

The statements are in `BoundedProjection/Main.lean`, in the namespace `BoundedProjection.Main`, and are numbered as in the paper. A projection from $A$ onto $M$ is a linear map $A\to M$ that is the identity on $M$. For a probability measure $\mu$ on the unitary group $\mathcal U(M)$, a map $\Phi\colon A\to M$ is $\mu$-harmonic if $\Phi(x)=\int\Phi(xu)u^*\,d\mu(u)$ for all $x\in A$. The normal part of a functional $\psi$ on $M$ is written $\psi_n$. The last column lists the axioms that each statement uses, by the codes under [Axioms](#axioms).

| Paper | Statement | Lean | Axioms |
|---|---|---|---|
| Theorem 1.1 | if a von Neumann algebra $M$ is a C\*-subalgebra of a C\*-algebra $A$ and there is a bounded projection from $A$ onto $M$, then there is a projection from $A$ onto $M$ of norm at most one | `theorem_1_1` | all except Sub, W, HT, To, KR |
| Corollary 1.2 | a von Neumann algebra $M\subset B(H)$ is complemented in $B(H)$, that is, the range of a bounded projection from $B(H)$, if and only if it is injective | `corollary_1_2` | all except Sub, To, KR |
| Corollary 1.2 | if $H\ne0$, the projection constant of $M$ in $B(H)$ is $1$ when $M$ is injective and $\infty$ otherwise | `corollary_1_2_projectionConstant` | all except Sub, To, KR |
| Corollary 1.3 | for a discrete group $G$, the group von Neumann algebra $L(G)$ is complemented in $B(\ell^2G)$ if and only if $G$ is amenable | `corollary_1_3` | all except Sub, HT |
| Theorem 2.1 | if $M$ is of type $\mathrm{II}_1$ with separable predual and $\tau$ is a faithful normal tracial state on $M$, there is a countably supported probability measure $\mu$ on $\mathcal U(M)$ such that every bounded linear map $T\colon M\to M$ that is $\mu$-harmonic and continuous on bounded sets for the $2$-norm $\Vert a\Vert_2=\tau(a^*a)^{1/2}$ satisfies $T(a)=T(1)a$ | `theorem_2_1` | L |
| Lemma 2.2 | if $\mu$ is a countably supported probability measure on $\mathcal U(M)$ and $P$ is a bounded projection from $A$ onto $M$, there is a $\mu$-harmonic projection $\bar P$ from $A$ onto $M$ with $\Vert\bar P\Vert\le\Vert P\Vert$, and $\bar P$ is left $M$-modular if $P$ is | `lemma_2_2` | Sa |
| Example 2.3 | for $M_0$ of type $\mathrm{II}_1$ with a faithful normal tracial state, $A=M_0\oplus M_0$, and its diagonal $M$, identified with $M_0$, there is a state $\varphi$ on $M_0$ such that $P(y_1,y_2)=y_1+\varphi(y_2-y_1)1$ is a projection from $A$ onto $M$ of norm at most $3$, and for $x=(0,1)$ the map $a\mapsto P(xa)$ is not continuous on the unit ball of $M$ for the $2$-norm | `example_2_3` | Sub |
| Lemma 3.1 | if $\mu$ is as in Theorem 2.1 and $\bar P$ is a $\mu$-harmonic projection from $A$ onto $M$, then for each $x\in A$ the equations $\omega(R(x))=\big(\omega(\bar P(x\,\cdot\,))\big)_n(1)$, $\omega\in M_*$, determine a unique $R(x)\in M$, and $R$ is a right $M$-modular projection with $\Vert R\Vert\le\Vert\bar P\Vert$, which is left $M$-modular if $\bar P$ is | `lemma_3_1` | Tak, Ak, Sa |
| Proposition 3.2 | if $M$ is of type $\mathrm{II}_1$ with separable predual and $P$ is a bounded projection from $A$ onto $M$, there is an $M$-bimodular projection $Q$ from $A$ onto $M$ with $\Vert Q\Vert_{\mathrm{cb}}\le\Vert P\Vert$ | `proposition_3_2` | L, Tak, Ak, Sa, Tr |
| Theorem 3.3 | if $A$ is unital, $1_A\in M$, and there is a completely bounded projection from $A$ onto $M$, then there is a projection from $A$ onto $M$ of norm at most one, which is a conditional expectation when $M\ne0$ | `theorem_3_3` | CS |

In Lean, a von Neumann algebra is a `WStarAlgebra`, a C\*-algebra with a Banach predual. The inclusion of $M$ in $A$ is a \*-homomorphism `ι : M →⋆ₙₐ[ℂ] A`, where $A$ may be non-unital, and a projection is a continuous linear map `P : A →L[ℂ] M` with `P (ι m) = m` for all `m`. In Sections 2 and 3, where $A$ is unital and $1_A\in M$, the inclusion is a unital \*-homomorphism `ι : M →⋆ₐ[ℂ] A`. A countably supported probability measure $\mu=\sum_k w_k\delta_{u_k}$ on $\mathcal U(M)$ is given by weights `w : ℕ → ℝ` and unitaries `u : ℕ → unitary M`. `Audit.lean` prints the axioms of every statement in the table.

## Definitions

The definitions used in the statements are in the following files.

| File | Definitions |
|---|---|
| `Basic/WStar.lean` | a chosen predual, `Predual`; the weak\* topology it defines, `weakStar`; normal maps and normal functionals |
| `Basic/Defs.lean` | finite, properly infinite, type I and type $\mathrm{II}_1$ algebras; separable predual; faithful normal tracial states, the $2$-norm `l2norm`, and continuity on bounded sets for it, `L2ContOnBounded`; the conclusion of Theorem 2.1, `LiouvilleProperty`; complete boundedness, `CBBound`; injectivity, `IsInjectiveCStar`, defined by the extension property for completely positive maps |
| `Basic/Group.lean` | $\ell^2(G)$, `L2G G`; the left and right regular representations; $L(G)=\lambda(G)''$, `groupVNA G`; amenability, `IsAmenableGroup`, defined by a left-invariant mean on $\ell^\infty(G)$ |
| `Section1/Cor12.lean` | the projection constant, `projectionConstant` |
| `Section2/Lemma22.lean` | $\mu$-harmonic maps, `IsHarmonic`, and the averaging operator $D$ of Section 2, `operator` |
| `Section2/Example23.lean` | the projection of Example 2.3, `exampleProjection` |
| `Section3/NormalPart.lean` | the normal part $\psi\mapsto\psi_n$, `normalPart` |
| `Section3/Lemma31.lean` | the maps $a\mapsto P(xa)$, `rightMulMap` |

## Axioms

The codes are those of the Results table. Each docstring in `BoundedProjection/Axioms.lean` gives the source.

| Paper | Lean | Source |
|---|---|---|
| Theorem 2.1 | `exists_liouville_measure` (L) | OpenAI, *Vanishing of higher bounded Hochschild cohomology* (2026), Theorems 2.1 and 3.3 |
| Theorem 3.3 | `contractive_of_cbProjection` (CS) | Christensen–Sinclair, Proc. London Math. Soc. 71 (1995), Theorem 5.1 |
| Section 3, equation (3.1) | `exists_normalPart` (Tak) | Takesaki, Tôhoku Math. J. 10 (1958), Theorem 3; Blackadar, *Operator Algebras* (2006), III.5.2 |
| Lemma 3.1 | `normal_l2ContOnBounded` (Ak) | Akemann, Trans. Amer. Math. Soc. 126 (1967), Corollary III.10; Blackadar III.2.5.21–22 |
| Sections 2 and 3 | `weakStar_continuous_mul_left`, `weakStar_continuous_mul_right` (Sa) | Sakai's theorem; Blackadar III.2.4 |
| Section 2 | `exists_trace_of_typeII₁` (Tr) | Blackadar III.2.5.8 |
| Section 4 | `finite_properlyInfinite_decomposition` (FP) | Blackadar III.1.4.1 |
| Section 4.1 | `typeI_typeII₁_decomposition` (TD) | Blackadar III.1.4.6–7 |
| Section 4.1 | `contractive_of_finite_typeI` (I) | Blackadar IV.2.2.10 and IV.2.1.3 |
| Section 4.1 | `tracial_approximation` (Ap) | Section 4.1, with Blackadar III.4.7.8 |
| Section 4.1 | `traced_decomposition` (CT) | Section 4.1, with Blackadar III.2.5.7 |
| Section 4.2 | `exists_cuntz_pair` (Cu) | Blackadar III.1.3.5 |
| Example 2.3 | `exists_proper_subprojection` (Sub) | Blackadar III.1.8 |
| Corollary 1.2 | `vonNeumannAlgebra_wstar` (W) | Blackadar III.2.4 |
| Corollary 1.2 | `injective_of_contractive_projection` (HT) | Hakeda–Tomiyama, Tôhoku Math. J. 19 (1967), Theorem 2.7; Blackadar IV.2.1.4 |
| Corollary 1.3 | `tomiyama` (To) | Tomiyama, Proc. Japan Acad. 33 (1957); Blackadar II.6.10.2 |
| Corollary 1.3 | `commutant_rightRegular_subset` (KR) | Kadison–Ringrose, *Fundamentals of the Theory of Operator Algebras II*, Theorem 6.7.2 |

## Build

Lean 4.35.0 and Mathlib v4.35.0, pinned by `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

## Layout

Everything is under `BoundedProjection/`, and `Main.lean` states the results.

| Directory | Contents |
|---|---|
| `Basic/` | The predual and the weak\* topology, the definitions, the regular representations, row and column norms, and cluster points of bounded maps |
| `Section1/` | Corollaries 1.2 and 1.3 |
| `Section2/` | The reduction to a unital inclusion, Lemma 2.2 and Example 2.3 |
| `Section3/` | Normal parts, Lemma 3.1 and Proposition 3.2 |
| `Section4/` | Central summands, finite and properly infinite algebras, and Theorem 1.1 |
| `Axioms.lean` | The eighteen axioms |

## License

MIT; see `LICENSE`.
