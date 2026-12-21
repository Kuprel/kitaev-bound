# Integer certificates for the Majorana chain

The [Sannomiya–Katsura model](https://arxiv.org/abs/1712.01148) has one Majorana per site. Here $N$ is even, $Q=\sum_j (g\gamma_j+i\gamma_{j-1}\gamma_j\gamma_{j+1})$ is periodic and $H=Q^2$. Theorem 6 in [Appendices L–M](../../paper/extensions.tex) proves positive energy per site for $|g|\ge 1.225$. Four interval certificates join the elementary estimate $e_{\rm M}(g)\ge (|g|-4/\pi)_+^2$. The actual transition is undetermined.

Use Python 3.10 or later with the standard library. Run from the repository root.

```sh
python3 -B checks/majorana/verify.py
python3 -B checks/majorana/test_certificate.py
```

The [record](../../verification/Majorana.log) gives exact lower bounds. Only the optional decimal display uses floating point.

## File format

Each JSON file gives the block size `block` in Majoranas, the two endpoint numerators `g` with denominator 1000, and a common integer scale `den` for `margin`, `witness`, `left` and `right`. Divide each of these latter coefficients by `den`. Masks are ordered by increasing integer value. Bit $j$ is Majorana $j$. Multiply the increasing product by $i$ for lengths equal to 2 or 3 modulo 4 to obtain the Hermitian word $M_S$.

* For $n=$ `block`, the odd witness uses all masks on $n-2$ sites with the low bit set and odd population count.
* Each boundary correction uses all nonzero masks on $n$ sites with the low bit clear and even population count. The coefficient of mask $S$ multiplies $M_S-\tau_{-\min S}M_S$. Its translation sum vanishes, including across the seam.
* The same witness is used at both endpoints. The corrections may differ. We used semidefinite optimization on 12 and 14 sites. For 18 and 20 sites we used Douglas–Rachford iterations between the space of allowed pairs of matrices and a cone with a positive margin. Both searches used reflection symmetry. We rounded the coefficients and verified the resulting inequalities independently of the solver.

[verify.py](verify.py) builds a local representative of half the anticommutator, adds the boundary correction, subtracts the claimed margin, clears denominators and tests the two realified parity blocks. An integer Walsh transform evaluates all signs of each Pauli flip. Diagonal dominance of an exact integer Gram residual proves strict positivity. Interpolation, reflection and the analytic estimate finish the proof. [test_certificate.py](test_certificate.py) checks the word representation and independently expands the translation sum and the original anticommutator as periodic Pauli strings. For larger rings it compares the translation orbits with their first site placed both at zero and at the seam. It tests the Walsh transform against direct matrices and verifies rejection of corrupted boundary data.
