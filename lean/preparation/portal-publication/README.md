# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Complement symmetry of the finite k-Plancherel chain (Linusson–Özdemir Conjecture 1)

## Original statement

    For every integer $k\ge 2$ and every $\lambda\in\mathcal R_k$, the stationary probabilities of $\lambda$ and its complement agree.
    $$
    \pi_k(\lambda)=\pi_k(\lambda^{\mathrm{comp}}).
    $$

## Source or original work

    Svante Linusson and Alperen Özdemir, The k-Plancherel Measure and a Finite Markov Chain, arXiv:2512.24346v1 (30 December 2025).

## Definitions and assumptions

    Fix an integer $k\ge 2$. For a partition $\lambda$ with parts at most $k$, let $l_i(\lambda)$ be the number of parts of size $i$. Define
    $$
    \mathcal R_k=\{\lambda:0\le l_i(\lambda)\le k-i\text{ for }1\le i\le k\}.
    $$
    For $\lambda\in\mathcal R_k$, its complement $\lambda^{\mathrm{comp}}$ has $l_i(\lambda^{\mathrm{comp}})=k-i-l_i(\lambda)$ for every $i$.
    
    A weak cover $\lambda\to_k\Lambda$ requires $\Lambda$ to contain $\lambda$ and have one more box, and requires $\Lambda^{\omega_k}$ to contain $\lambda^{\omega_k}$. The $k$-conjugate is obtained by passing to the corresponding $(k+1)$-core, transposing it, and projecting back to a $k$-bounded partition. For a bounded partition $\eta$ of size $n$, write $d^{(k)}_\eta=[x_1\cdots x_n]s^{(k)}_\eta$ for the squarefree coefficient of the $k$-Schur function. Reduce a bounded partition by removing all possible rectangles of width $i$ and height $k+1-i$ for each $i$. Denote the resulting partition by $\operatorname{red}_k(\eta)$. The finite chain has transition probabilities
    $$
    P_k(\lambda,\mu)=
    \sum_{\substack{\lambda\to_k\Lambda\\ \operatorname{red}_k(\Lambda)=\mu}}
    \frac{d^{(k)}_\Lambda}{(|\lambda|+1)d^{(k)}_\lambda}.
    $$
    Let $\pi_k$ be the stationary probability distribution of this chain on $\mathcal R_k$.
