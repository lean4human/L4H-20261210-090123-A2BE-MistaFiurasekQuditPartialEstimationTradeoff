# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mišta–Fiurášek conjecture on optimal qudit partial-estimation fidelity trade-offs

## Original statement

    Let $N\ge 1$ and $d\ge 2$ be integers. Use the covariance-reduced positive-semidefinite seed model of Section II for partial estimation of $N$ identical uniformly distributed pure qudits, with one output qudit and a classical state estimate. Write $G$ for mean estimation fidelity and $F$ for mean output fidelity.
    
    Prove the Mišta–Fiurášek conjecture (Eq. (2)): for every
    $$\frac{N}{N+d-1}\le G\le\frac{N+1}{N+d},$$
    the maximum feasible output fidelity at that fixed $G$ is
    $$F_{\max}(G)=\frac{1}{N+d}+\left(\sqrt{(d-1)\left(\frac{N+1}{N+d}-G\right)}+\sqrt{N\left(G-\frac{N}{N+d}\right)}\right)^2.$$
    In particular, every feasible seed with that estimation fidelity has $F\le F_{\max}(G)$, and some feasible seed attains equality.

## Source or original work

    Ladislav Mišta Jr. and Jaromír Fiurášek, Optimal partial estimation of quantum states from several copies, arXiv:quant-ph/0606112v1 (13 June 2006), Introduction, Eq. (2), and Section IV, pp. 4–5. Phys. Rev. A 74, 022316 (2006), DOI 10.1103/PhysRevA.74.022316.

## Definitions and assumptions

    Let $D(M,d)=\binom{M+d-1}{d-1}$ and let $H_{+,M}^{(d)}$ be the symmetric subspace of $(\mathbb C^d)^{\otimes M}$. Its orthonormal occupation basis is indexed by $n=(n_0,\ldots,n_{d-1})\in\mathbb N^d$ with $\sum_i n_i=M$. Each basis vector is the normalized sum of all words of occupation $n$. Let $\Pi_{+,N+1}^{(d)}$ denote the sum of the projectors onto these basis vectors for $M=N+1$. Let $J$ embed $H_{+,N}^{(d)}\otimes\mathbb C^d$ into $(\mathbb C^d)^{\otimes(N+1)}$, sending an occupation vector tensored with an output basis vector to the corresponding word-space vector. Define the two source operators (Eqs. (10), (12)) on the input–output space by
    $$R_F=\frac{J^\dagger(\Pi_{+,N+1}^{(d)})^{T_{\rm in}}J}{D(N+1,d)},\qquad R_G=\operatorname{Tr}_{\rm out}[R_F(I_{\rm in}\otimes |0\rangle\langle0|)]\otimes I_{\rm out}.$$
    Here $T_{\rm in}$ transposes the first $N$ word factors in the standard basis. A feasible seed is any complex positive-semidefinite matrix $\chi$ on $H_{+,N}^{(d)}\otimes\mathbb C^d$ with $\operatorname{Tr}(\chi)=D(N,d)$ (Schur normalization, p. 2). Its scores are $G=\operatorname{Re}\operatorname{Tr}(\chi R_G)$ and $F=\operatorname{Re}\operatorname{Tr}(\chi R_F)$ (Eq. (11)). All seeds with these constraints are included in the optimization. The covariance and Choi reduction to this model is supplied by Section II.
