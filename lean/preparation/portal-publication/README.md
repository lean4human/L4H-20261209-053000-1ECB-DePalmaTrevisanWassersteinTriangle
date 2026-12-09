# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Triangle inequality for the modified De Palma–Trevisan quantum Wasserstein distance in finite dimensions

## Original statement

    Let \(\mathcal H\) be a finite-dimensional complex Hilbert space and \(A=(A_j)_{j=1}^k\) any finite family of self-adjoint observables on \(\mathcal H\). For density operators \(\rho,\sigma\), a coupling \(\Pi\) is a density operator on \(\mathcal H\otimes\mathcal H^*\) with \(\operatorname{tr}_{\mathcal H^*}\Pi=\sigma\) and \(\operatorname{tr}_{\mathcal H}\Pi=\rho^{\mathsf T}\). Write \(\mathcal C(\rho,\sigma)\) for the set of these couplings and use the quadratic cost
    \[
    C_A=\sum_{j=1}^k (A_j\otimes I-I\otimes A_j^{\mathsf T})^2,\qquad
    D_A^2(\rho,\sigma)=\min_{\Pi\in\mathcal C(\rho,\sigma)}\operatorname{tr}(C_A\Pi).
    \]
    Subtract the mean of the two squared self-costs before taking the square root,
    \[
    d_A(\rho,\sigma)=\sqrt{D_A^2(\rho,\sigma)
    -\tfrac12\bigl(D_A^2(\rho,\rho)+D_A^2(\sigma,\sigma)\bigr)}.
    \]
    For every such \(\mathcal H\) and \(A\), does every triple of density operators \(\rho,\omega,\tau\) satisfy
    \[
    d_A(\rho,\tau)\le d_A(\rho,\omega)+d_A(\omega,\tau)\,?
    \]

## Source or original work

    Giacomo De Palma and Dario Trevisan, Quantum optimal transport: quantum channels and qubits, arXiv:2307.16268v1 (30 July 2023). §5.3, p. 17, Remark 5.6 and Eq. (5.42), triangle inequality component. Couplings and the cost are defined in Definition 5.4, p. 14, and §5.2, Eqs. (5.24)–(5.25), p. 15.

## Definitions and assumptions

    Each state is positive semidefinite and has trace one. Transposes are taken on the dual factor, with the observables and states written in a common orthonormal basis. De Palma and Trevisan's Eq. (5.40) makes the radicand nonnegative. All states have finite energy in finite dimensions. The question concerns the triangle inequality for every finite self-adjoint family. Remark 5.6 mentions possible non-degeneracy assumptions for separation of distinct states.
