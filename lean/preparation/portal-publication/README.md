# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equivalence of the complex PPT-squared and the real and complex IPT-squared conjectures

## Original statement

    For each positive integer $n$, let $M_n(K)$ be the full matrix algebra over $K\in\{\mathbb R,\mathbb C\}$. Consider the following three conjectures.
    
    - $\mathrm{PPT}^2(\mathbb C)$ says that for every $n\ge 1$ and every complex-linear PPT map $\Phi\colon M_n(\mathbb C)\to M_n(\mathbb C)$, the composite $\Phi\circ\Phi$ is entanglement breaking over $\mathbb C$.
    - $\mathrm{IPT}^2(\mathbb C)$ and $\mathrm{IPT}^2(\mathbb R)$ both say that, for the indicated field $K$, the composite $\Phi\circ\Phi$ is entanglement breaking over $K$ for every $n\ge 1$ and every $K$-linear IPT map $\Phi\colon M_n(K)\to M_n(K)$.
    
    Are the three conjectures equivalent? The target is the conjunction
    
    $$
    \bigl(\mathrm{PPT}^2(\mathbb C)\iff\mathrm{IPT}^2(\mathbb C)\bigr)
    \;\land\;
    \bigl(\mathrm{IPT}^2(\mathbb C)\iff\mathrm{IPT}^2(\mathbb R)\bigr).
    $$
    
    Each conjecture quantifies over all matrix sizes before the equivalences are taken.

## Source or original work

    Giulio Chiribella, Kenneth R. Davidson, Vern I. Paulsen, and Mizanur Rahaman, Positive Maps and Entanglement in Real Hilbert Spaces, arXiv:2207.02510v2 (14 May 2023), DOI 10.1007/s00023-023-01325-x. §9.2, p. 25, first sentence after the proof of Proposition 9.9. “We do not know if these conjectures are equivalent.”

## Definitions and assumptions

    The Choi matrix of $\Phi$ is $C_\Phi=\sum_{i,j}E_{ij}\otimes\Phi(E_{ij})$, where $E_{ij}$ are the matrix units. A map is PPT (positive partial transpose) if it is completely positive and $(\tau_n\otimes\mathrm{id}_n)(C_\Phi)$ is positive semidefinite, where $\tau_n$ is ordinary transpose on the first factor. It is IPT (invariant under partial transpose) if it is completely positive and $(\tau_n\otimes\mathrm{id}_n)(C_\Phi)=C_\Phi$. Complete positivity means that every amplification $\Phi\otimes\mathrm{id}_r$ preserves positive semidefiniteness.
    
    A map is entanglement breaking over $K$ if, for every $r\ge 1$ and every positive semidefinite $P$ on $K^n\otimes K^r$, its image under $\Phi\otimes\mathrm{id}_r$ is a finite sum of $xx^*\otimes yy^*$ with $x\in K^n$ and $y\in K^r$. The conjectures concern all such linear maps, with no unitality or trace-preservation hypothesis.
