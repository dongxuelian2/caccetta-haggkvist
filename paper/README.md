# Chinese manuscripts

| Document | Status |
| --- | --- |
| [有向围长猜想的一个次二次充分条件](../output/pdf/subquadratic-zh.pdf) | The [Lean proof](../formal/CH/Polynomial.lean) covers $g\ge10^{384}$, $r^{32}\le3^{32}g^{33}$ |
| [用反向计数扩大精确范围](../output/pdf/reverse-count-zh.pdf) | The [Lean proof](../formal/CH/Reverse.lean) covers $g\ge10^7$, $5r\le6g$ |
| [有向围长的两个有限范围定理](../output/pdf/finite-bounds-zh.pdf) | The theorem statements are proved in [Lean](../formal/README.md) |
| [大围长有向图的阶数与最小出度](../output/pdf/directed-girth-zh.pdf) | Research draft with a proposed vanishing additive error. Only selected steps have been formalized |

The papers share the initial estimates in [basic-zh.tex](basic-zh.tex). The finite estimates do not rely on any claim in the asymptotic draft.

For a plain edition run XeLaTeX twice from this directory on `polynomial-zh.tex`, `reverse-zh.tex`, `finite-zh.tex` or `long-girth-zh.tex`. A TeX distribution with CTeX, Fandol, TeX Gyre Pagella and TikZ is required. To add the running headers and page numbers as in the included editions, use Python 3.10 or later with `pypdf` and `reportlab` installed.

~~~sh
python build.py
~~~

The script typesets each file twice, checks the outlines and writes the PDFs to `output/pdf` at the project root. Use `python build.py polynomial-zh` to rebuild only the paper on the subquadratic bound. The optional `--work` argument preserves intermediate files in the specified directory.
