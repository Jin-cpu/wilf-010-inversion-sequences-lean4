# 文献与数据核查记录

更新日期为 2026-12-26。此文件供作者留存。

## 原始数据

Gökhan Yıldırım，[*Enumeration of inversion sequences avoiding 010 and some patterns of length four*](https://doi.org/10.15672/hujms.1785478)，*Hacettepe Journal of Mathematics and Statistics* **55** (4), 1677–1687 (2026)。

已按[期刊原文](https://dergipark.org.tr/en/download/article-file/5248148)逐行核对表 1。**57 行、596 个已发表数值全部准确，与独立复算完全一致。** 其中 35 行列至长度 10，18 行列至长度 11，4 行列至长度 12。表题在第 1685 页，数据位于第 1686–1687 页。

- 第 1678 页的引言另有 “reducing the number of cases to 42” 一句。这里把“全部准确”严格限定于表 1 已刊的 596 个计数。本文对全部 75 个标准模式直接验证，自身含 010 的为 15 个，非冗余的为 60 个。手稿直接给出完备性证明与补充表，不评论原文的这一行文字。
- 第 1685 页的结论使用 “may be Wilf-equivalent”，列出六对候选关系。正文称其为候选关系或开放问题。
- 第 1687 页中，3012 和 3201 两行均止于长度 11，末项均为 1,006,469。将枚举延伸至长度 12 得到 6,751,302 和 6,751,299。
- 补充的三个非冗余模式为 1022、1032、1203。配套表 `table1.tsv` 保留来源页码和原表末列位置，并为 60 个非冗余模式提供从长度 1 至 12 共 720 项数据。列 `published_through` 为 0 代表该模式为本次补充。将首列按文本读入可以保留前导零。
- 核对原 PDF 时可运行 `python -B check_table1.py --pdf path/to/Yildirim-2026.pdf`，需安装 PyMuPDF。脚本会重新提取原表并逐项比较。原文文件的 SHA-256 为 `fd11ec3730ab97499d4346cce647b761c35c74d712e4d2048977e2d6ea7d030f`。

## 既有工作与范围

Yıldırım 的定理 1.6 已处理 0211 与 0212，引理 1.9 已处理 0312 与 0321。引理 1.9 用到 Testart 关于 010 与另一个长度三模式的工作。正文注明此前成果，并给出自足构造。还需区分只禁止一个长度四模式的研究与本文固定禁止 010 的问题。相关文献包括 Hong 与 Li 的 *Length-Four Pattern Avoidance in Inversion Sequences* 以及 [Gezer 与 Yıldırım 的相关工作](https://doi.org/10.15672/hujms.1602878)。

此前同一项目的检索记录覆盖期刊网站、公开网页和 arXiv。Google Scholar 的访问遇到人工验证。尚无穷尽所有预印本、在线优先文章及未公开研究的依据。对新增的按出现次数等分布的结果，亦应单独核对研究范围与定义。

## 用户提供的被引记录

下表为用户本人于 **2026-12-26** 通过官方 API 实测后提供的记录。对象为 DOI `10.15672/hujms.1785478`。

| 数据源 | 字段 | 当日值 |
|---|---|---:|
| [Crossref](https://api.crossref.org/works/10.15672/hujms.1785478) | `is-referenced-by-count` | 0 |
| [OpenAlex](https://api.openalex.org/works/https://doi.org/10.15672/hujms.1785478) | `cited_by_count` | 0 |

这仅反映两个索引在查询时的收录情况。更新延迟、尚未入库的引用、使用其他文献标识的预印本或未引用该文的独立研究，均可能影响结果。**不能由两个零值推断首创性。** 稿件中的新颖性陈述保留 “to the best of our knowledge” 的限定。被引数仅作查重工作记录。

## 建议投稿措辞

> Our independent enumeration confirms that all 596 numerical entries in the 57 rows of Table 1 of Yıldırım (2026) are accurate. We complement Table 1 by including three omitted patterns and resolve the six open pairs. The additional patterns are 1022, 1032 and 1203. Five of the proposed equivalences hold for every length. For the remaining pair, 3012 and 3201, the two sequences agree through length 11, as reported in Table 1. Extending the enumeration to length 12 separates them by three.

> These results give, to the best of our knowledge, the first complete Wilf classification of classical length-four patterns on 010-avoiding inversion sequences.

“首个完整分类”的范围限于固定 010 的逆序列与另一个经典长度四模式。该限定不涉及单禁型问题，也不对八组等价分别主张优先权。
