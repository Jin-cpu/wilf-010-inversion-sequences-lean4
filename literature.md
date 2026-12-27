# 文献与数据核查记录

更新日期：2026-12-27 · v1.2.0

## 原始数据

Gökhan Yıldırım，[*Enumeration of inversion sequences avoiding 010 and some patterns of length four*](https://doi.org/10.15672/hujms.1785478)，*Hacettepe Journal of Mathematics and Statistics* **55** (4), 1677–1687 (2026)。

已按[期刊原文](https://dergipark.org.tr/en/download/article-file/5248148)逐行核对表 1。**57 行、596 个已发表数值全部准确，与独立复算完全一致。** 其中 35 行列至长度 10，18 行列至长度 11，4 行列至长度 12。表题在第 1685 页，数据位于第 1686–1687 页。

- 第 1678 页的引言另有 “reducing the number of cases to 42” 一句。这里把“全部准确”严格限定于表 1 已刊的 596 个计数。本文对全部 75 个标准模式直接验证，自身含 010 的为 15 个，非冗余的为 60 个。手稿直接给出完备性证明与补充表，不评论原文的这一行文字。
- 第 1685 页的结论使用 “may be Wilf-equivalent”，列出六对候选关系。正文称其为候选关系或开放问题。
- 第 1687 页中，3012 和 3201 两行均止于长度 11，末项均为 1,006,469。将枚举延伸至长度 12 得到 6,751,302 和 6,751,299。
- 补充的三个非冗余模式为 1022、1032、1203。配套表 [table1.tsv](table1.tsv) 保留来源页码和原表末列位置，并为 60 个非冗余模式提供从长度 1 至 12 共 720 项数据。列 `published_through` 为 0 代表该模式为本次补充。将首列按文本读入可以保留前导零。
- 核对原 PDF 时可运行 `python -B check_table1.py --pdf path/to/Yildirim-2026.pdf`，需安装 PyMuPDF。脚本会重新提取原表并逐项比较。原文文件的 SHA-256 为 `fd11ec3730ab97499d4346cce647b761c35c74d712e4d2048977e2d6ea7d030f`。

## 英文稿所引原始文献

1. [Auli 与 Elizalde，2019](https://doi.org/10.23638/DMTCS-21-2-6)，*Discrete Math. Theor. Comput. Sci.* **21** (2), #6。逆序列语境下“strong Wilf equivalence”术语来源。
2. [Callan、Jelínek 与 Mansour，2023](https://doi.org/10.37236/11603)，*Electron. J. Combin.* **30** (3), #P3.19。[刊本](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i3p19/pdf)第 15 页推论 16 和第 16 页例 18 给出单禁型 $3012\sim3210\sim3201$ 及 $2201\sim2210$。它们以全部逆序列为母集。第 16 页观察 19 给出保守模式及集合的例子，包含 $100$ 和 $\{010,100\}$。第 17 页推论 20 说明可以附加保守限制。
3. [Corteel、Martinez、Savage 与 Weselcouch，2016](https://doi.org/10.46298/dmtcs.1323)，*Discrete Math. Theor. Comput. Sci.* **18** (2)。[刊本首页](https://dmtcs.episciences.org/1323/pdf)标明文章号 #2。1323 是平台上的记录编号。
4. [Hong 与 Li，2022](https://doi.org/10.37236/10948)，*Electron. J. Combin.* **29** (4), #P4.37。[刊本](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p37/pdf)第 11 页猜想 20 提出单禁型 $3012$ 与 $3201$ 的问题。修订稿使用正式发表版本的编号。
5. [Mansour 与 Shattuck](https://doi.org/10.1515/puma-2015-0016)，*Pure Math. Appl.* **25** (2), 157–176。[刊本首页](https://reference-global.com/pdf/10.1515/puma-2015-0016)列 2015，Crossref 记录印刷年份 2015、在线年份 2016。稿件采用卷期年份 2015。
6. [Testart，2025](https://doi.org/10.37236/13750)，*Electron. J. Combin.* **32** (4), #P4.46。[刊本](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p46/pdf)第 47 页第 4.13 节讨论 $\{010,201\}$ 与 $\{010,210\}$，并将已有双射归给 Yan 与 Lin。
7. [Wang，2026，软件与数据 v1.2.0](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.2.0)。[Zenodo 概念 DOI](https://doi.org/10.5281/zenodo.25649643) 标识整个版本系列；[历史归档核验](archive/README.md)另列。
8. [Yan 与 Lin，2020](https://doi.org/10.23638/dmtcs-22-1-23)，*Discrete Math. Theor. Comput. Sci.* **22** (1), #23。[发行版全文](https://arxiv.org/pdf/1912.03674v3)定理 8.2 证明存在保持模式 $010$ 的双射，对应 $201$ 与 $210$。修订稿保留了原始归属。
9. [Yıldırım，2026](https://doi.org/10.15672/hujms.1785478) 定理 1.6 和引理 1.9 已分别处理 $0211/0212$ 和 $0312/0321$。引理 1.9 使用上述长度三结果。本文另给自足证明。

## 固定 010 的适用范围

英文修订稿第 3.2 节单独说明 $010$ 本身不满足保守性。$0003112$ 与 $0003121$ 的各字母重数、弱纪录的位置与取值相同，只有后者含 $010$。这个例子用于说明限制条件，未归为观察 19 的原文。推论 20 保证在禁止 $100$ 和同时禁止 $010,100$ 时，单禁型的等价链仍成立。相减可知，所有长度上，只要 $100$ 不出现，两种 $010$ 状态各自的差均为零。

在长度 12，按 $3012$ 侧的避免数减去 $3201$ 侧，含 $100$ 且避开 $010$ 的差为 $+3$，两者均出现的差为 $-3$。四行表已由两套算法独立核对，见[数据和方法](refinement/README.md)。该细分没有单独的 Lean 证明。

此前同一项目的检索记录覆盖期刊网站、公开网页和 arXiv。Google Scholar 的访问遇到人工验证。尚无穷尽所有预印本、在线优先文章及未公开研究的依据。对新增的按出现次数等分布的结果，亦应单独核对研究范围与定义。

## 被引记录的时间范围

下表为作者于 **2026-12-26** 通过官方 API 查询的记录。对象为 DOI `10.15672/hujms.1785478`。

| 数据源 | 字段 | 当日值 |
|---|---|---:|
| [Crossref](https://api.crossref.org/works/10.15672/hujms.1785478) | `is-referenced-by-count` | 0 |
| [OpenAlex](https://api.openalex.org/works/https://doi.org/10.15672/hujms.1785478) | `cited_by_count` | 0 |

这仅反映两个索引在查询时的收录情况。更新延迟、尚未入库的引用、使用其他文献标识的预印本或未引用该文的独立研究，均可能影响结果。**不能由两个零值推断首创性。** 稿件中的新颖性陈述保留 “to the best of our knowledge” 的限定。被引数仅作查重工作记录。

## 修订稿使用的核查和优先权措辞

> Our independent enumeration confirms that all 596 numerical entries in the 57 rows of Table 1 of Yıldırım [9] are accurate. We complement Table 1 by including three omitted patterns and resolve the six open pairs. The additional patterns are 1022, 1032 and 1203.

> These results give, to the best of our knowledge, the first complete Wilf classification of classical length-four patterns on 010-avoiding inversion sequences.

“首个完整分类”的范围限于固定 010 的逆序列与另一个经典长度四模式。该限定不涉及单禁型问题，也不对八组等价分别主张优先权。
