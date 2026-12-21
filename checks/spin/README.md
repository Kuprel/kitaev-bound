# Spin-block certificates

These are finite certificates for the periodic chain in [the model](../../Kitaev/Model.lean). The verifier works with real spin matrices. All numbers in a certificate are integers. The proof needs neither the optimizer nor an estimate of its accuracy.

From the project root, run

```sh
python3 -B checks/spin/verify.py --through 46010
python3 -B checks/spin/test_block.py
```

The first command uses Python 3.10 or later and a C++17 compiler with signed `__int128` support, such as GCC or Clang. It compiles the reduced checker in a temporary directory, verifies both endpoints of every interval needed for [Theorem 1](../../output/pdf/kitaev-bound.pdf), checks for gaps and removes the temporary executable. Set `CXX` to the path of your compiler if needed. The second command tests rejection of corrupted inputs, compares 16 full matrices with their reductions, and checks the Pauli Hamiltonian against the squared charge for 25 pairs of ring sizes and couplings.

The [fifteen-site theorem](lean/Bound46010.lean) proves $0.4601<p<0.49925$ for the first zero. Use `--through 46010` for Theorem 1 in both verifiers. The older `--paper` option and the default retain the fourteen-site endpoint `46001` for reproducibility. The integer checker also includes the overlapping interval through `46004` when run with `--through 46010`.

For the **sharper lower bound in Theorem 5**, run the extended integer calculation from the project root.

~~~sh
python3 -B checks/spin/verify.py --extend
~~~

This uses the usual tests through $0.46001$, then checks both $a=0.46001$ and $b'=0.46010005$ with the fifteen-site data at margin 10. It skips the optional overlap ending at $0.46004$. For $b=0.4601$ the same witness and affine boundary give $b'=b+(b-a)/1800$. With $H$ defined below, the exact matrix at the new endpoint, after an additional scaling by 1800, is $1801H_b-H_a$. The verifier checks it directly. With the fixed header, $|H_{ij}|<2^{98}$ at both original endpoints, so the combination is below $2^{110}$ before the adaptive scaling. All subsequent bounds below apply. The [log](../../verification/SpinExtended.log) includes the interval coverage and the uniform bound $e>10^{-38}$. This extension is specific to the C++ verifier with the stated margins.

The slower command below uses only unbounded Python integers and the standard library. It also checks an additional eleven-site certificate in the full spin basis. The last command compares the generated kernel proofs for the four-, six-, seven-, nine- and ten-site witnesses byte for byte with their Lean sources.

```sh
python3 -B checks/spin/verify.py --python --extra
python3 -B checks/spin/make_lean.py --check
```

| Closed interval | Sites | Certificate | Matrix order used in the test |
| --- | ---: | --- | ---: |
| $[0,0.44]$ | 4 | `spin_44000.txt` | 8 per parity |
| $[0.439,0.455]$ | 6 | `spin_45500.txt` | 32 per parity |
| $[0.455,0.457]$ | 7 | `spin_45700.txt` | 64 per parity |
| $[0.457,0.4584]$ | 9 | `spin_45840.txt` | 256 per parity |
| $[0.4584,0.4586]$ | 10 | `spin_45860.txt` | 512 per parity |
| $[0.4584,0.459]$ | 11 | `block_45900.txt.gz` or `spin_45900.txt` | 512 reduced or 1,024 per parity |
| $[0.459,0.4595]$ | 12 | `block_45950.txt.gz` | 1,024 reduced |
| $[0.4595,0.4598]$ | 13 | `block_45980.txt.gz` | 2,048 reduced |
| $[0.4598,0.46001]$ | 14 | `block_46001.txt.gz` | 4,096 reduced |
| $[0.46001,0.46004]$ | 14 | `block_46004.txt.gz` | 4,096 reduced |
| $[0.46001,0.4601]$ | 15 | `block_46010.txt.gz.001` through `.003` | 8,192 reduced |

The final three files are consecutive parts of **one** gzip stream. The verifiers read them in order. The final interval starts at $0.46001$, so the step to $0.46004$ gives an independent check of the overlap and a better quantitative bound there.

The ten-site and eleven-site intervals start at the same point. Either eleven-site file suffices for its interval. The two encodings come from the same numerical solution rounded in different bases. The ten-site certificate provides a separate proof of the shorter step to $0.4586$.

## Checking the full result with Lean

Lean checks the spin words through ten sites and the reduced matrices from eleven sites onward. The root package checks the periodic spin model, the thermodynamic argument, the reduction, the upper bound and the four-, six-, seven- and nine-site witnesses. The separate driver adds the larger witnesses and proves the final statements from these inputs. It starts from `Kitaev.SpinBase` and skips the overlapping ten-site test. The `--paper` run ends with the first fourteen-site block.

With the toolchain and cache described in the [project instructions](../../README.md#verify-the-proofs), run the following commands at the project root.

```sh
export LEAN_NUM_THREADS=1
lake build
lake env python3 -B checks/spin/kernel.py --through 46010 --jobs 3
```

The driver builds in `.lake/spin/`. Plan for about 12 GiB there for the fifteen-site theorem. It leaves the generated Lean sources, binary inputs, compiled modules and individual logs there. The long checks can take many hours. Each worker checks one set of rows at a time. Reduce `--jobs` to 1 if memory is limited. For a single worker allow at least 24 GiB of RAM. The largest step can use about 17 GiB for one Lean process. The `--paper` calculation omits this step. Use `--through 45900` for a shorter test of the first reduced interval, including the [negative tests](lean/Reject.lean). Use `--resume` to reuse unchanged files from your own local run. For a fresh check omit it. The Gram generator uses a small C++17 dot product routine by default. The slower `--pure` option uses Python integers for that step too.

* [fit.py](fit.py) computes the columns of a candidate Gram factor. [BatchData](lean/BatchData.lean) turns the binary inputs into expressions containing literal natural numbers. The generator and the optimizer are outside the trusted proof.
* [Batch](lean/Batch.lean) defines the tests. [Sound](lean/Sound.lean) proves `Theory.KitaevBatch.certificate`, which turns those tests into positivity over the entire interval. The proof verifies the first-flip and parity constraints, the routing of indices, both triangles of the matrix and the product with the Gram factor. Taking the Hermitian part covers possible asymmetry in the supplied data.
* [generate.py](generate.py) emits source files for the finite tests. The kernel reduces each group using `decide +kernel`. [Pack](lean/Pack.lean) joins consecutive groups. [Cache](lean/Cache.lean) expands the dot products, and [Tails](lean/Tails.lean) restores the omitted zero prefixes of triangular columns algebraically. The kernel verifies both optimizations against the original expression.
* [SpinInterval](../../Kitaev/SpinInterval.lean) defines `DensityBound x y` to mean that the energy density exceeds $10^{-55}$ on $[x,y]$. Its `join` lemma needs only overlap. [SpinBase](../../Kitaev/SpinBase.lean) combines the first four intervals. [Paper](Paper.lean) joins four more intervals through $0.46001$. [Bound46010](lean/Bound46010.lean) covers the final step to $0.4601$.
* [ProofAudit](lean/ProofAudit.lean) prints [the definition of Bounds and the fourteen-site proof](../../verification/Paper.log) and the [fifteen-site theorems](../../verification/SpinAudit46010.log). The declaration `Theory.KitaevSpin46010.paper` proves `Theory.KitaevPaper.Bounds 0.4601`. The audit rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

### Supplementary intervals

For the fourteen-site corollary, use `--through 46001`. The fifteen-site theorem `Theory.KitaevSpin46010.first_zero_pauli` gives the sharper endpoint for the [Pauli Hamiltonian](../../Kitaev/SpinTests.lean).

Use `--through 46004` for a separate [fourteen-site calculation](lean/Bound46004.lean). Each supplementary Lean run checks four more statements covering the interval, the uniform density bound, the limit for arbitrary ground energies and the first zero.

The [ten-site calculation](Ten.lean) is independent of these larger tests. It checks a subinterval also covered by the eleven-site proof. It can take several hours and about 18 GiB of RAM. To run it after the root build, use

```sh
lake env lean -j1 -R checks/spin -o .lake/build/lib/lean/Kitaev/SpinTen.olean checks/spin/Kitaev/SpinTen.lean
lake env lean -j1 checks/spin/Ten.lean
```

The reduced Lean tests prove strict positivity using local margin 1. At order 8,192, [fit.py](fit.py) first multiplies all four integer arrays by eight to leave room for a fixed diagonal reserve. This multiplies $T_+$ by eight. A positive margin after this rescaling still implies strict positivity in the original units. Lean independently checks the rescaled matrices. Write $H_1=2\,\mathrm{den}\,(T_+-I)$ and $d=2^m$. The kernel checks every entry of
$2^{56}(H_1-2^{27}I)-GG^{\mathsf T}$ against the absolute error bound $2^{70}$. The diagonal reserve covers all errors because $d\,2^{70}\le 2^{56}2^{27}$ for $d\le8192$. The fields are packed in base $2^{160}$. The proof bounds the coefficients before recovering the individual inequalities. The stronger quantitative energy estimate below uses the separate integer verifiers with a larger margin.

For the larger triangular factors the generator groups columns by their common zero prefix. All fields have bias $2^{71}$, so a prefix of mathematical zeros consists of repeated copies of the bias. To multiply a group by the entries in one row, [Tails](lean/Tails.lean) stores the remaining digits as $y$ and uses $2^{320}y+1$. The low 320 bits of the accumulated product give the sum of the row multipliers. They cannot overflow, since there are at most 8,192 multipliers, each below $2^{160}$. The high part gives the product with the shortened columns. Shifting this product to its original position and adding the omitted prefix times the sum of the multipliers recovers the entire dot product. Lean checks the reconstructed factor, so any change to the factor still has to pass all the matrix inequalities.

## An explicit energy floor in Lean

The fourteen-site run checks $e(\alpha)>10^{-55}$ on $[0,0.46]$ as `Theory.KitaevPaper.uniform`. The fifteen-site run checks the same inequality on $[0,0.4601]$ as `Theory.KitaevSpin46010.uniform`. In each namespace `pauli` applies to every sequence of Pauli ground energies. These estimates follow from the same endpoint tests without further matrix checks.

The estimate uses only the range of the stored coefficients. In the reduced tests the two arrays $D=U+E_1(S)$ and $S$ have entries of absolute value at most $2^{71}$. The witness is a sum of three terms after substituting $U=D-E_1(S)$. Inserting zeros, multiplying by Pauli signs and averaging with the adjoint preserve these bounds. The short tests have the smaller entry bound $2^{51}$. A Hermitian matrix of order at most $32768$ with entries of absolute value at most $3\cdot 2^{71}$ has norm at most $V=32768\cdot 3\cdot 2^{71}$. The unit margin therefore gives $e\ge 1/(58V^2)>10^{-55}$. The separate integer calculation uses the actual row sums and larger margins to obtain $e>10^{-36}$.

## From the local matrix to a strict bound

Number the sites from zero. The first site is the least significant bit. Tensor products below are written in site order. Let $X$ flip a bit, $Z=\operatorname{diag}(1,-1)$, $P_n=Z^{\otimes n}$, $D_n=P_{n-1}\otimes I$ and $Z_{\lt j}=\prod_{i<j} Z_i$. The charge on the block is

$$
 R_n=(1-\alpha)\sum_{j=0}^{n-1}Z_{\lt j}X_j
       +\alpha\sum_{j=1}^{n-1} Z_{\lt j-1}X_j.
$$

This formula includes both end linear terms. The auxiliary open charge in Section 2 of [the earlier lower-bound paper](https://github.com/Kuprel/kitaev-bound/blob/v1.1.1/output/pdf/kitaev-bound.pdf) omits the right one. The open convention of [Miura, Shimomura and Totsuka, Eq. (5)](https://arxiv.org/pdf/2310.19493#page=2) omits both. The periodic charge is $Q_n=R_n+\alpha X_0 Z_{n-1}$, with $H=Q_n^2/2$. [SpinModel](../../Kitaev/SpinModel.lean) checks the equality at every length.

For $M,N\ge1$, joining two cut chains gives
$R_{M+N}=R_M\otimes I+P_M\otimes R_N+\alpha D_M\otimes X_0$.
The first two terms anticommute. In both this join and the periodic closure, let $W$ be the charge before adding the link, $W+\alpha V$ the new charge and $a,a'$ their respective minimum energies. Then

$$
 a+\alpha^2/2-\sqrt{2}\,\alpha\le a'\le a+\alpha^2/2.
$$

Here is the spin argument behind both inequalities, also proved in [SpinEstimate](../../Kitaev/SpinEstimate.lean). Write $[W,V]_+=(WV+VW)/2$, $F_j=Z_{\lt j}X_j$, $G_j=Z_{\lt j}X_{j+1}$ for $j<L-1$ and $G_{L-1}=X_0Z_{L-1}$. If the added link is $V=G_x$, the Pauli signs give

$$
 [W,V]_+=\big((1-\alpha)(F_x+F_{x+1})+\alpha(G_{x-1}+G_{x+1})\big)V .
$$

Indices are cyclic. Omit absent links and count each term once. The linear pair has norm $\sqrt2$ by anticommutation. The same holds for two neighboring links when both are present on at least four sites. On a three-site ring write $A,B,C,D$ for the four terms in order. Then $AC,BD,CD$ are pairwise anticommuting Hermitian involutions, giving $\|(A+B+C+D)^2\|\le4+2\sqrt{3}\le8$. Thus the bracket norm is at most $\sqrt{2}$ at $\alpha=0$ and $1/2$, and hence on the whole interval by convexity. Expanding the square gives the lower estimate since $V^2=I$. For the upper estimate, conjugate by $Z_{\lt x}Y_x$. This negates $W$ and fixes $V$. The two conjugate Hamiltonians have the same minimum, and their average is $W^2/2+\alpha^2I/2$.

Let $f_n$ be the least energy of $R_n^2/2$. For a join, $a=f_M+f_N$ and $a'=f_{M+N}$. Thus $f_n+\alpha^2/2$ is subadditive and $f_n+\alpha^2/2-\sqrt{2}\,\alpha$ is superadditive. Their quotients by $n$ have a common limit $e(\alpha)$. Both $ne(\alpha)$ and, by restoring the seam, $E_n$ lie between these quantities, giving $|E_n/n-e(\alpha)|\le \sqrt{2}\,\alpha/n$ for every $n\ge3$.

Let $A$ be symmetric and anticommute with $P_n,D_n,X_0$. Write $[R,A]_+=(RA+AR)/2$. For a symmetric boundary matrix $B$ on $n-1$ sites the test is

$$
 [R_n,A]_+ + B\otimes I-I\otimes B \succeq \mu I, \qquad \mu>0. \tag{1}
$$

Both endpoints of an interval have the same $A$ and $\mu$. Interpolate only $B$. Affinity in $\alpha$ gives (1) throughout the closed interval. Different intervals can use different witnesses.

Here is the passage to the limit. On $M=N+n-1$ sites place $A$ at offsets $0$ through $N-1$, prefixing each copy with a string of $Z$ operators. Let $S_N$ denote their sum. Appending a site contributes $((1-\alpha)P_n+\alpha D_n)\otimes X$ to the charge. Prepending one gives $Z\otimes R_n+(1-\alpha)X_0+\alpha X_1$. The three anticommutation relations make both extensions preserve the bracket, with identity padding. Summing (1) cancels all but two terms of the boundary corrections. Thus

$$
 [R_M,S_N]_+\succeq(N\mu-2\lVert B\rVert)I.
$$

Disjoint translates anticommute because of the prefix, so at most $N(2n-1)$ ordered products survive in $S_N^2$. If $V\ge\lVert A\rVert$ then $\lVert S_N^2\rVert\le N(2n-1)V^2$. Expand the nonnegative square of $R_M-\mu S_N/((2n-1)V^2)$, divide by twice the length and pass to the limit. The boundary estimate above gives the same density for the periodic chain. Consequently

$$
 e(\alpha)\ge \frac{\mu^2}{2(2n-1)V^2}>0.
$$

[Quantitative](../../Kitaev/Quantitative.lean) proves this estimate for any local margin $\mu$ and norm bound $V>0$. The Lean parameter is one less than the number of sites. The full-word checker uses the sum of absolute witness coefficients for $V$. The reduced checker uses the sum of two maximum absolute row sums. The four-site certificate covers $[0,0.44]$ directly. The [analytic estimate](../../Kitaev/Analytic.lean) below $\pi/(\pi+4)$ supplies an independent check on part of this interval. The [upper theorem](../../Kitaev/Upper/Result.lean) supplies existence of a first zero and a strict upper bound. Positivity on a closed interval starting at zero puts the first zero strictly to its right, regardless of whether the density is monotone.

## Full spin words

The header gives $n$, the denominator $D=100000$, and the two endpoint numerators. Each row `A x z a` adds $a X^x Z^z$ to $A$, while `B x z b0 b1` supplies the two coefficients for the boundary. The masks $x,z$ are hexadecimal. A word maps $|i\rangle$ to $(-1)^{|i\mathbin{\&}z|}|i\mathbin{\oplus}x\rangle$, where $|i|$ counts set bits. Symmetry is equivalent to even $|x\mathbin{\&}z|$. An odd $|x|$, no flip on the last site and a $Z$ on the first site give the three required anticommutations. Each boundary word has even $|x|$.

[check.py](check.py) forms $D$ times (1) by multiplying words. A term of $R_n$ and a word of $A$ either commute or anticommute. Only the commuting pairs survive in the half anticommutator. A Walsh transform evaluates the signs of the words for all basis states. The result preserves parity, so the checker verifies both parity sectors independently, subtracting $D\mu I$ in each.

### A small example covering the origin

In the four-site file divide all entries by $10^8$. Writing $W(x,z)=X^x Z^z$, one gets

$$
 A=91 W(2,1)+11 W(2,9)-6 W(7,5).
$$

Use $B_0=0$ and

$$
 B_{0.44}=-36 W(0,1)-20 W(0,2)-18 W(0,3)-4 W(0,7)
          +20 W(3,0)-13 W(3,3)-3 W(6,0).
$$

Each of the four order-eight tests has margin $1/100$ in these units. This gives $e(\alpha)\ge 1/1632960000$ on $[0,0.44]$. Thus the entire lower bound can be obtained in the spin representation by the same local test.

## Reducing a longer block

Here $n=m+2$ and $d=2^m$. All matrices are real and symmetric. The data specify $U$ on $m$ sites and $S,b$ on $m-1$ sites. Only $b$ varies between the two endpoints. Let $E_p(W)$ be the extension to $m$ sites given by

$$
 (E_p W)_{ij}=
 \begin{cases}
 W_{i\bmod(d/2),j\bmod(d/2)} & |i\mathbin{\oplus}j|\equiv p\pmod 2,\\
 0 & \text{otherwise}.
 \end{cases}
$$

Set $C=E_1(S)$ and $B=E_0(b)$. They are odd and even, respectively, under parity. Both commute with the last flip. In its $+1$ eigenspace they restrict to $S$ and $b$. Require $U$ to anticommute with both parity and $X_0$. The full witness is

$$
 A=U\otimes I\otimes I + Z\otimes C\otimes I .
$$

It satisfies all three anticommutation conditions. Its norm is at most the sum of the maximum absolute row sums of $U$ and $S$, since each row of $C$ contains exactly one copy of the corresponding row of $S$ with zeros inserted.

Define $K=[R_{m+1},C\otimes I]_+$. For the boundary in (1) take $K+B\otimes I$. The first term of $A$ gives $[R_{m+1},U\otimes I]_+\otimes I$ by right extension. For the second use $R_{m+2}=Z\otimes R_{m+1}+(1-\alpha)X_0+\alpha X_1$. The three contributions are $I\otimes K$, zero, and $\alpha Z\otimes[X_0,C]_+\otimes I$. The boundary difference replaces $I\otimes K$ by $K\otimes I$. Thus the left side of (1) is $T\otimes I$ with

$$
 T=[R_{m+1},(U+C)\otimes I]_+
       +\alpha Z\otimes[X_0,C]_+ + B\otimes I-I\otimes B.
$$

$T$ commutes with $X_m$ and with $P_{m+1}$. Since these two symmetries anticommute, parity exchanges the two eigenspaces of $X_m$ without changing $T$. It suffices to check the $+1$ subspace. On it the matrix becomes

$$
 T_+=[R_m+(1-\alpha)P_m+\alpha D_m,U+C]_+
 +\alpha Z\otimes[X_0,S]_+ + B-I\otimes b. \tag{2}
$$

The reduced matrix has one quarter the original dimension. [Reduced.lean](../../Kitaev/Reduced.lean) proves the extension formulas and `Theory.KitaevReduced.interval_positive` in Lean. It takes the two inequalities (2) as hypotheses. The [soundness theorem](lean/Sound.lean) derives these inequalities from packed integer tests. The integer verifiers and the batched Lean calculation check the concrete endpoint inequalities independently.

### Reduced certificate format

Each gzip file decompresses to whitespace-separated decimal integers. Its header is `m den lo hi`, where the couplings are `lo/den` and `hi/den`. Write $h=d/2$. The remaining numbers are four consecutive arrays.

1. For $0\le i<j<h$ in lexicographic order, let $k=2j+[(-1)^{|i|}=(-1)^{|j|}]$. Set $U_{2i,k}=U_{k,2i}$ to the next integer. Set $U_{2i+1,k\oplus1}=U_{k\oplus1,2i+1}$ to its negative. All other entries are zero. This enforces the parity and first-flip conditions.
2. Read the upper triangle of $S$, including its diagonal, in row order. Reflect it into the lower triangle.
3. Read $b$ for the left endpoint in the same triangular format.
4. Read $b$ for the right endpoint in the same triangular format.

The verifier forms $H=2\,\mathrm{den}\,(T_+-\mu I)$. The independent integer test uses $\mu=2800$ on the reduced blocks through $0.46004$ and $\mu=100$ on the fifteen-site block. With the norm bounds above, this gives $e(\alpha)>10^{-33}$ on $[0,0.46004]$ and $e(\alpha)>10^{-36}$ on $[0,0.4601]$. Passing `--margin 1` checks all reduced blocks at unit margin in their original units. For example, in row $i$ of the scaled charge, the coefficient of flip $2^j$ is $(\mathrm{den}-t)(-1)^{|i\mathbin{\&}(2^j-1)|}$ plus $t(-1)^{|i\mathbin{\&}(2^{j-1}-1)|}$ for $j>0$. At $j=m$ the flip becomes the identity in the selected subspace. The other rows of (2) use only the parity tests, a shift of the indices by one bit and the first flip on $S$.

### Exact positivity check

For a symmetric integer matrix $H$ the verifiers construct an integer lower triangular matrix $G$ and a positive integer $s$. They explicitly check

$$
 (sH-GG^\mathsf{T})_{ii} \ge \sum_{j\ne i}|(sH-GG^\mathsf{T})_{ij}|
$$

for every row. For a symmetric residual this implies positive semidefiniteness by $2|x_i x_j|\le x_i^2+x_j^2$. As $GG^\mathsf{T}$ is positive semidefinite, so is $H$. The smallest difference of the two sides is the reported row slack. The strictly positive margin in (1) was already subtracted before this calculation.

To find $G$, at position $(i,j)$ below the diagonal subtract the dot product of the previous $j$ entries from $sH_{ij}$, then round the quotient by $G_{jj}$ to an integer. Add the absolute error to the two affected rows. Choose diagonal entries by integer square roots after leaving a reserve for the accumulated rounding errors. A failed pivot or dominance test rejects the file. The proof depends only on the final inequalities.

[block.py](block.py) uses unbounded integers. [check_block.cpp](check_block.cpp) uses a different scale and reserve. Its finite-width arithmetic has the following bounds.

* Input coefficients have magnitude below $2^{63}$, $m\le 14$ and $\mathrm{den}\le 10^8$ and $1\le\mu<2^{31}$. Each term of the charge product is below $2^{91}$ in magnitude, and every entry of $H$ is below $2^{98}$. The first small factors and indices fit in 32 bits. Sums and products involving the coefficients are promoted to signed 128-bit integers before evaluation.
* Let $M$ be the maximum diagonal entry. The checker requires $M>0$, rejects off-diagonal magnitudes above $M$ and rejects nonpositive diagonals before scaling them. With $L=2^{125}$ and $s=\lfloor L/M\rfloor$, every scaled entry has magnitude at most $L$.
* Every partial row of $G$ has squared norm at most $L$. The code checks each proposed entry before appending it. The integer square root on the diagonal preserves this bound. By Cauchy–Schwarz every partial dot product also has magnitude at most $L$. Thus the residual numerator has magnitude at most $2L$. Each pivot is below $2^{63}$.
* The absolute rounded quotient is checked to be below $2^{63}$ before squaring it or converting it to 64 bits. Each off-diagonal error is at most half a pivot. There are fewer than $2^{14}$ such errors per row. The diagonal residual is between zero and $L$. For a proposed diagonal remainder $r>0$, the checker leaves room for the errors already incurred plus $\lfloor\sqrt{r}/2\rfloor$ per later row. It also checks the actual row sums after the final row. All operations fit within the signed range.

### How the witnesses were found

The search used real symmetric matrices and independent endpoint boundary corrections. It started with a small semidefinite program and extended feasible directions to longer chains. Averaging the left and right placements of a positive matrix preserves its lower bound. This provides an initial matrix on the next block.

To improve a candidate, diagonalize the two endpoint matrices and compute the linear response to changes of the shared witness and the two boundary matrices. Give priority to entries involving low eigenvalues. In an eigenbasis with eigenvalues $\lambda_i$, select pairs with small $(\lambda_i-c)(\lambda_j-c)$, where $c$ is slightly below the smallest eigenvalue. Solve the least-squares equations for these entries and iteratively reduce the weighted change on the rest. A line search monitors the smaller of the two endpoint eigenvalues. On the longer blocks, the term $Z\otimes C\otimes I$ and the compensating $K$ above make it possible to search over more sites while testing a smaller matrix.

Finally round the shared witness once, round each boundary separately and discard all numerical eigenvalue estimates. The integer files and the checks above suffice to reproduce the bound. Small negative eigenvalues during a search do not prove that a coupling is inaccessible to a given block size.

The optional [search example](search/run.py) illustrates this procedure for the fourteen-site interval $[0.46001,0.46004]$. It uses the supplied starting point, NumPy, CuPy and a CUDA GPU. Run `python3 -B checks/spin/search/run.py --smoke` for one update and a check of the change of basis. To attempt the full example on a GPU with at least 24 GiB of free memory, run `python3 -B checks/spin/search/run.py --out candidate_46004.txt.gz`. The program writes a new candidate and submits it to the integer verifier. Trajectories can change with the numerical libraries and hardware. This example illustrates the optimization only. All proofs use the committed integer files.
