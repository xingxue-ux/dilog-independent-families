# dilog-independent-families

**带符号素数与混合族：二重对数超越性机器的一批显式推论**  
*Signed primes, mixed log/dilog families, and a reciprocal-pair rank theorem*

这是一份简短的研究笔记（加上可运行的精确验算脚本），它从 [siqiliu-tsinghua/Li2Transcendental](https://github.com/siqiliu-tsinghua/Li2Transcendental)（提交 `9b1b8681fc28c2817712f312f75ec0d5346491e8`）中**两条比其 README 主表更强的 Lean 4 定理**出发，推出了一批此前未被显式写出的代数独立结论。

- 论文全文：[`paper/note.md`](paper/note.md)
- 秩表证书：[`results/rank_table.md`](results/rank_table.md) · [`results/rank_table.json`](results/rank_table.json) · [`results/verify_log.txt`](results/verify_log.txt)
- 精确校验脚本：[`scripts/symbol_rank.py`](scripts/symbol_rank.py) · [`scripts/verify.py`](scripts/verify.py)
- Lean 命题目录（未在本仓库编译）：[`lean/Corollaries.lean`](lean/Corollaries.lean)

---

## 主要结果

以 $\overline{\mathbb Q}$ 记 $\mathbb Q$ 在 $\mathbb C$ 里的代数闭包。记 $\mathrm{Li}_2^{(0)}=\texttt{li2}$、$\mathrm{Li}_2^{(1)}=\texttt{upper}$ 为底仓库二重对数的两支（在割线 $[1,\infty)$ 上不同，其余点相同），$G$ 为 Catalan 常数。对素数 $p$，$\varepsilon_p\in\{\pm1\}$ 是任意符号。

**定理 A（带符号素数，无限族）.** 任意给每个素数 $p$ 选符号 $\varepsilon_p=\pm1$ 与支 $b_p\in\{0,1\}$，无限族
$$
\{\pi,G\}\ \cup\ \{\mathrm{Li}_2^{(b_p)}(\varepsilon_p\,p):p\text{ 素数}\}
$$
在 $\overline{\mathbb Q}$ 上代数独立（即每个有限子族都代数独立）。

**定理 B（逐素数任取对数 / 两支）.** 对每个素数 $p$，任意选 $\log(\varepsilon_p p)$（主值）、$\mathrm{Li}_2^{(0)}(\varepsilon_p p)$、$\mathrm{Li}_2^{(1)}(\varepsilon_p p)$ 三者之一。这些选出的数与 $\pi,G$ 联合代数独立。

**定理 C（增广）.** 在定理 B 的设定下，还可同时加入底仓库的 `zetaAndL` 族（含所有奇数 ζ 值、Hoffman 多重 ζ 生成元、全部非平凡本原 Dirichlet $L$-值，特别地 $G=L(2,\chi_{-4})$）；所得无限族仍在 $\overline{\mathbb Q}$ 上代数独立。

**定理 D（互反素数对的精确秩）.** 对奇素数 $p$，记 $s(q)$ 为底仓库的有理 Li₂ 符号（$s(q)_{r,p}=v_r(q)v_p(1-q)-v_p(q)v_r(1-q)$）。
- $p=3$ 时 $s(-1/3)=2\,s(1/3)$，$\operatorname{rank}_{\mathbb Q}(s(1/3),s(-1/3))=1$，并且（实二重对数意义下）
  $$
  2\,\mathrm{Li}_2(1/3)-\mathrm{Li}_2(-1/3)=\frac{\pi^2}{6}-\frac{(\log 3)^2}{2}.
  $$
- $p>3$ 时 $\operatorname{rank}_{\mathbb Q}(s(1/p),s(-1/p))=2$。从而
  $\{\pi,G\}\cup\{\log q:q\text{ 素数}\}\cup\{L(1/p),L(-1/p)\}$
  在 $\overline{\mathbb Q}$ 上代数独立，且对任意 $\texttt{logField}\subseteq F\subseteq\texttt{pairLogsField}$ 有
  $\operatorname{trdeg}_F F(L(1/p),L(-1/p))=2$。

证明见 `paper/note.md`。定理 A–C 是底仓库定理的实例化；定理 D 的证明包含独立的赋值分类讨论与 $p=3$ 恒等式的初等推导。

---

## 新意与诚实声明（Status）

**不是本工作提供的**：引理 L1–L3、R1–R2 的 Lean 证明及机器检验。它们属于上游仓库（其 README 自述：Lean 4.34.1，206 个模块，68 项检查全过，公理依赖只有 `propext`、`Classical.choice`、`Quot.sound`）。

**本工作提供的**：
1. 上述显式新陈述（带符号素数无限族、混合对数/两支族、增广族、$\{1/p,-1/p\}$ 的精确秩定理）；
2. 定理 D 的完整证明（含 $p=3$ 的显式恒等式初等证明）；
3. 精确有理数验算脚本与秩表证书。

**没有做的**：
- 本机没有 Lean 工具链，**没有重新编译 Lean**；`lean/Corollaries.lean` 只是可与上游仓库一起编译的命题目录（未编译）。
- PSLQ / 高精度数值检查只是感性旁证，不构成代数独立的证明。
- 不宣称本笔记的陈述具有优先权；也未穷尽文献检索。

---

## 目录结构

```
.
├── README.md
├── LICENSE
├── paper/
│   └── note.md                 # 论文全文（中文；Markdown + LaTeX）
├── scripts/
│   ├── symbol_rank.py          # vp / commCoeff / liSymbol 的精确复刻 + 符号秩
│   └── verify.py               # 运行全部校验，写 results/
├── results/
│   ├── rank_table.md           # 人读秩表
│   ├── rank_table.json         # 机器读秩表
│   └── verify_log.txt          # 运行日志
└── lean/
    └── Corollaries.lean        # Lean 命题目录（需放入上游仓库编译；本仓库未编译）
```

## 复现校验

依赖：Python 3（在 3.13.7 上测试）、[`sympy`](https://pypi.org/project/sympy/) 1.14.0、[`mpmath`](https://pypi.org/project/mpmath/) 1.3.0。

```bash
python scripts/symbol_rank.py
python scripts/verify.py
```

`verify.py` 本次运行全部通过，核心数字：

- 精确符号零集：`liSymbol(q)=0 ⇔ q ∈ {0,1,-1,1/2,2}`，在 1,890 个有理数上核对通过；
- 奇素数 $3\le p<200$：`rank{s(1/p),s(-1/p)}` 只有 $p=3$ 为 1，其余全为 2；
- 既约 $0<q<1$、分母 $\le 60$ 的 `rank{s(q),s(-q)}`：秩 1 仅 $q=1/2,1/3$；
- $2L(1/3)-L(-1/3)=\pi^2/6-\tfrac12\log^2 3$：120 位精度差为 0；
- PSLQ（120 位，`maxcoeff=10^6`）对 5 个实值族：均未发现整数关系。

## 与上游的关系

底仓库的 README 主表只列了 T1–T4（代数点超越性分类、与 π 的独立性分类、素数对数族、π 与 G 独立），但其 `Li2Project/Main.lean` 导入了更强的结果：

- `Li2Project.independent_dilogs`（`Dilog/Multiplicative.lean:25-29`）——本笔记定理 A–B 的引擎；
- `Li2Project.independent_logOrDilog`（`Dilog/Multiplicative.lean:16-23`）——定理 B 的引擎；
- `Li2Project.zetaAndL_with_logOrDilog`（`Dilog/MixedFamily.lean:73-85`）——定理 C 的引擎；
- `Li2Project.zetaAndL_with_primeLips`（`Dilog/PrimeLips.lean:71`）——上游已证 `zetaAndL` 加上所有素数的两支独立；
- `Li2Project.independent_iff_symbols`、`rational_trdeg_finite`（`Dilog/Rank.lean:37-41,74-77`）——定理 D 的引擎。

## 许可证

本仓库原创文档与代码采用 MIT License，见 [LICENSE](LICENSE)。上游仓库及其依赖适用各自的许可证。
