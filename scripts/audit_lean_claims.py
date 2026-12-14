#!/usr/bin/env python3
"""
Automated theorem, structure, and assumption auditor for Pompeiu_Complete_Formalization.lean.

Produces:
  - audit/theorem_audit.json
  - documentation/THEOREM_ASSUMPTION_AUDIT.md

Classifies every `#print axioms`-audited declaration in the pure-Init formalization into:
  - Category A: Pure Algebraic / Combinatorial / OrderedField / Abstract Fixed-Point Lemmas
  - Category B: Conditional Structural Implications (explicitly listing analytic hypotheses / structure fields)
  - Category C: Decidable Integer / Rational Arithmetic Kernel Certificates (external mpmath.iv CAP bounds)

Also audits every `structure` / `class` field to flag analytic theorems bundled as record assumptions.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "Pompeiu_Complete_Formalization.lean"
AUDIT_JSON = ROOT / "audit" / "theorem_audit.json"
AUDIT_MD = ROOT / "documentation" / "THEOREM_ASSUMPTION_AUDIT.md"

CAP_SOURCE_MAP = {
    "Pompeiu.CAP1Sphere": "cap_certifiers/cap1_s2_rigorous_certifier.py",
    "Pompeiu.CAP3Isolation": "cap_certifiers/cap3_d10_rigorous_certifier.py",
    "Pompeiu.CAP4Atlas": "cap_certifiers/cap4a_d23_rigorous_certifier.py & cap4b_d42_rigorous_certifier.py",
    "Pompeiu.CAP5Convex2D": "cap_certifiers/cap5_convex_2d_rigorous_certifier.py",
    "Pompeiu.FrontierG1G2": "cap_certifiers/g1_g2_cap5b_92irrep_certifier.py",
    "Pompeiu.FrontierG3": "cap_certifiers/g3_cap7_chiral_certifier.py",
    "Pompeiu.FrontierF5": "cap_certifiers/f5_noneuclidean_final_closures.py",
    "Pompeiu.FrontierG6": "cap_certifiers/g6_higher_rank_non_k_inv_verify.py",
    "Pompeiu.StageB1a": "cap_certifiers/b1a_spectral_bifurcation_atlas.py",
    "Pompeiu.StageB2b": "cap_certifiers/b2b_hyperbolic_and_liegroups.py",
    "Pompeiu.FrontierF2": "cap_certifiers/f2_chiral_asymmetric_search.py",
    "Pompeiu.FrontierF3": "cap_certifiers/f3_infinite_families_scaling.py",
    "Pompeiu.FrontierF4": "cap_certifiers/f4_pde_obstructions_verify.py",
    "Pompeiu.FrontierG4G7": "cap_certifiers/g4_g7_cusps_regularity_verify.py",
    "Pompeiu.FrontierG5": "cap_certifiers/g5_spectral_floors_verify.py",
}

ANALYTIC_HYPOTHESIS_PATTERNS = [
    ("HelmholtzDoubleLayerData", "Bundles jump relations, normal-derivative continuity, Rellich exterior uniqueness, and Green exterior vanishing as structure fields"),
    ("SchifferMomentData", "Bundles Parseval/Pohozaev mass identity and Cauchy-Schwarz moment bounds as structure fields"),
    ("h_bourget", "Assumes Siegel (1929) / Bourget's hypothesis on Bessel zeros as a hypothesis"),
    ("h_rohleder", "Assumes Rohleder (2025/2026) Neumann-Dirichlet interlacing mu_{k+2} < lambda_k as a hypothesis"),
    ("h_filonov", "Assumes Filonov (2004) interlacing mu_{k+1} < lambda_k as a hypothesis"),
    ("h_courant", "Assumes Courant nodal domain theorem as a hypothesis"),
    ("h_levine", "Assumes Levine-Weinberger convex interlacing as a hypothesis"),
    ("h_weyl", "Assumes Weyl eigenvalue stability / perturbation bound as a hypothesis"),
    ("h_killing", "Assumes Killing vector field independence / orbit-stabilizer dimension bound as a hypothesis"),
    ("h_green", "Assumes Green's identity / integration by parts as a hypothesis"),
    ("h_pohozaev", "Assumes Rellich-Pohozaev identity as a hypothesis"),
    ("h_paley", "Assumes Paley-Wiener / Holmgren unique continuation as a hypothesis"),
    ("h_schiffer", "Assumes Schiffer PDE / boundary condition identities as a hypothesis"),
    ("h_nonreal_analytic", "Assumes Williams/Kinderlehrer-Nirenberg analytic regularity as a hypothesis"),
    ("h_stampacchia", "Assumes Stampacchia / Calderón-Zygmund regularity as a hypothesis"),
    ("h_cks", "Assumes Caffarelli-Karp-Shahgholian free-boundary regularity as a hypothesis"),
    ("h_j1", "Assumes Bessel function / zero property as a hypothesis"),
    ("J_val", "Models Bessel zero predicate abstractly rather than Mathlib BesselJ"),
    ("IsNonPompeiu", "Models Pompeiu failure as an abstract predicate rather than integral over rigid motions"),
    ("ArcLocal", "Models arc-local geometric predicate abstractly"),
]


def strip_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and ch == '"' and (i == 0 or src[i - 1] != "\\"):
            in_str = not in_str
            out.append(ch)
            i += 1
        elif not in_str and ch == "/" and nxt == "-":
            depth += 1
            out.append("  ")
            i += 2
        elif not in_str and depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif not in_str and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def parse_declarations(clean_lines: list[str]) -> dict[str, dict]:
    decls: dict[str, dict] = {}
    scope_stack: list[tuple[str, str]] = []  # ("namespace"|"section", name)
    n = len(clean_lines)
    i = 0
    while i < n:
        line = clean_lines[i]
        stripped = line.strip()

        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\s*$", stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            i += 1
            continue

        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.]+))?\s*$", stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            i += 1
            continue

        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$", stripped)
        if m_end and scope_stack:
            target = m_end.group(1)
            if target:
                # Pop matching scope
                for idx in range(len(scope_stack) - 1, -1, -1):
                    if scope_stack[idx][1] == target:
                        scope_stack.pop(idx)
                        break
            else:
                scope_stack.pop()
            i += 1
            continue

        m_anon_inst = re.match(r"^instance\s*:\s*([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)", stripped)
        if m_anon_inst and not line.startswith((" ", "\t")):
            short_name = f"inst{m_anon_inst.group(1)}{m_anon_inst.group(2)}"
            ns_parts = [name for sk, name in scope_stack if sk == "namespace"]
            full_name = ".".join(ns_parts + [short_name]) if ns_parts else short_name
            decls[full_name] = {
                "full_name": full_name,
                "short_name": short_name,
                "namespace": ".".join(ns_parts),
                "kind": "instance",
                "line": i + 1,
                "signature": stripped,
                "proof": "where",
            }
            i += 1
            continue

        m_decl = re.match(
            r"^(?:private\s+|protected\s+)?(theorem|lemma|instance|def)\s+([A-Za-z0-9_']+)\b",
            stripped,
        )
        if m_decl and not line.startswith((" ", "\t")):
            kind, short_name = m_decl.group(1), m_decl.group(2)
            ns_parts = [name for sk, name in scope_stack if sk == "namespace"]
            full_name = ".".join(ns_parts + [short_name]) if ns_parts else short_name
            start_line = i + 1
            buf = [line]
            j = i + 1
            while j < n:
                s = clean_lines[j].strip()
                if re.match(
                    r"^(private\s+|protected\s+)?(theorem|lemma|def|structure|class|instance|inductive|namespace|end|section|#print|abbrev)\b",
                    s,
                ) and not clean_lines[j].startswith((" ", "\t")):
                    break
                buf.append(clean_lines[j])
                j += 1
            block = "\n".join(buf)
            sig, _, proof = block.partition(":=")
            decls[full_name] = {
                "full_name": full_name,
                "short_name": short_name,
                "namespace": ".".join(ns_parts),
                "kind": kind,
                "line": start_line,
                "signature": sig.strip(),
                "proof": proof.strip(),
            }
            i = j
            continue

        i += 1
    return decls


def parse_structures(clean_lines: list[str]) -> list[dict]:
    structs = []
    ns_stack: list[str] = []
    n = len(clean_lines)
    i = 0
    while i < n:
        line = clean_lines[i]
        stripped = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\s*$", stripped)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$", stripped)
        if m_end and ns_stack:
            ns_stack.pop()
            i += 1
            continue

        m_st = re.match(r"^(structure|class)\s+([A-Za-z0-9_']+)", stripped)
        if m_st and not line.startswith((" ", "\t")):
            kind, name = m_st.group(1), m_st.group(2)
            full_name = ".".join(ns_stack + [name]) if ns_stack else name
            start_line = i + 1
            fields = []
            j = i + 1
            while j < n:
                raw = clean_lines[j]
                s = raw.strip()
                if s and not raw.startswith((" ", "\t")):
                    break
                if s and ":" in s and not s.startswith(("extends", "where", "|")):
                    fname = s.split(":", 1)[0].strip()
                    if re.match(r"^[A-Za-z0-9_']+$", fname):
                        fields.append({"name": fname, "decl": s})
                j += 1
            structs.append(
                {
                    "kind": kind,
                    "full_name": full_name,
                    "line": start_line,
                    "field_count": len(fields),
                    "fields": fields,
                }
            )
            i = j
            continue
        i += 1
    return structs


def classify_theorem(decl: dict) -> dict:
    sig = decl["signature"]
    proof = decl["proof"]
    full = decl["full_name"]
    ns = decl["namespace"]

    # Detect pure decide arithmetic kernel certificates
    proof_compact = re.sub(r"\s+", " ", proof)
    is_decide_cert = (
        bool(re.search(r"\bdecide\b", proof_compact))
        and ("certificate" in full.lower() or "cert" in full.lower() or re.fullmatch(r"by\s+decide|by\s+refine\s+.*decide.*|by\s+(?:constructor|refine|exact).*\bdecide\b.*", proof_compact) is not None or ("⟨" in proof_compact and "decide" in proof_compact and len(proof_compact) < 600))
    )
    # Even stricter check: no universal variables over R/Type/Prop, ground Nat/Int/Bool arithmetic
    has_ground_decide = bool(re.search(r"\bdecide\b", proof_compact)) and not re.search(r"OrderedField|MetricSpaceOF|HelmholtzDoubleLayerData|SchifferMomentData", sig)

    analytic_flags = []
    for pat, desc in ANALYTIC_HYPOTHESIS_PATTERNS:
        if pat in sig:
            analytic_flags.append({"pattern": pat, "note": desc})

    # Detect quantifier-free / abstract-hypothesis conditional propositions
    has_prop_hypotheses = bool(re.findall(r"\(\s*h[A-Za-z0-9_']*\s*:", sig))

    if has_ground_decide or is_decide_cert:
        category = "C_decidable_arithmetic_cert"
        cat_label = "Class C: Decidable Integer/Rational Arithmetic Kernel Certificate"
        source = CAP_SOURCE_MAP.get(ns, "External Python CAP / symbolic computation")
    elif analytic_flags:
        category = "B_conditional_structural"
        cat_label = "Class B: Conditional Structural Implication (Analytic Hypotheses Assumed)"
        source = "Abstract algebraic implication from assumed analytic hypotheses"
    else:
        # Check if it models a PDE/spectral/geometric statement via abstract scalar hypotheses
        abstract_domain_keywords = [
            "Schiffer", "Pompeiu", "Noether", "Kuranishi", "Pohozaev",
            "B1a", "B1b", "B2a", "B2b", "C1", "C2", "C3",
            "G1", "G2", "G3", "G4", "G5", "G6", "G7",
            "F2", "F3", "F4", "F5", "O1", "O2", "O3", "M1",
        ]
        # Pure algebraic/combinatorial/inequality vs conditional scalar model
        if any(k in full for k in ["weighted_cauchy_schwarz", "banach_fixed_point", "half_add_half", "QRat", "ofNat", "pow", "mul", "add", "sub", "div", "three_rolling_balls", "heron_factorization", "chiral_minimum", "chiral_skewness", "ellipsoid_6line_sos", "rectangle_floor", "limacon", "nodal_graph_euler", "borel_geometric_sum", "su2_so3_3adic", "su2_so3_exponential", "lommel_positivity", "a2_cubic_ideal", "kostant_det_lower_bound", "pohozaev_mass_and_isospectral", "noether_bordered_3x3", "riccati_two_line", "legendre_pi_sq", "three_line_rational_grid", "golden_window", "block_schur", "curvature_positivity", "radii_polynomial", "vekua_saddle_doubling", "mobius_simple_pole", "rational_sakai", "exact_circle_steepest", "cone_positivity", "stampacchia", "subharmonic", "nonap_closure", "discrete_and_block", "krein_rutman_and_kyfan", "peetre_base", "weighted_lp_exponents", "four_geometry_lp", "orbit_stabilizer", "shape_variation", "pohozaev_cancellation", "cstar_lt_one", "hankel_exact_cancellation", "cubic_sign_dichotomy", "pole_curvature_boost", "polar_normal_radial", "frenet_quartic", "s2_max_principle", "ivt_bifurcation", "pure_quadratic_5mode", "complexified_quadric", "generalized_koch"]):
            if has_prop_hypotheses and any(tag in full for tag in ["stampacchia", "subharmonic", "cone_positivity", "krein_rutman", "orbit_stabilizer", "connected_exterior", "annulus_no_double_zero", "unconditional_2d_mu7", "six_normal_mu8", "no_local_jet", "universal_ball_isolation", "zero_excess_implies", "boundary_double_layer", "real_part_schiffer", "mass_floor", "universal_first_gap", "mu_gt"]):
                category = "B_conditional_structural"
                cat_label = "Class B: Conditional Structural Implication (Analytic Hypotheses Assumed)"
                source = "Conditional implication over abstract real/integer parameters"
            else:
                category = "A_pure_algebraic_combinatorial"
                cat_label = "Class A: Pure Algebraic / Combinatorial / OrderedField / Abstract Fixed-Point Lemma"
                source = "Self-contained algebraic / combinatorial proof"
        elif has_prop_hypotheses:
            category = "B_conditional_structural"
            cat_label = "Class B: Conditional Structural Implication (Analytic Hypotheses Assumed)"
            source = "Conditional implication over abstract hypotheses"
        else:
            category = "A_pure_algebraic_combinatorial"
            cat_label = "Class A: Pure Algebraic / Combinatorial / OrderedField / Abstract Fixed-Point Lemma"
            source = "Self-contained algebraic / combinatorial proof"

    hyp_names = re.findall(r"\(\s*(h[A-Za-z0-9_']*)\s*:", sig)
    return {
        "full_name": full,
        "namespace": ns,
        "line": decl["line"],
        "category": category,
        "category_label": cat_label,
        "uses_decide": bool(re.search(r"\bdecide\b", proof_compact)),
        "hypothesis_params": hyp_names,
        "analytic_flags": analytic_flags,
        "external_source": source,
    }


def main() -> None:
    src = LEAN_FILE.read_text(encoding="utf-8")
    clean = strip_comments(src)
    clean_lines = clean.splitlines()

    # Forbidden tokens scan (comment-stripped)
    forbidden = {}
    for tok in ["sorry", "admit", "native_decide", "axiom "]:
        matches = re.findall(rf"\b{tok.strip()}\b", clean)
        forbidden[tok.strip()] = len(matches)

    # Analytic concept scan (comment-stripped)
    analytic_terms = {}
    for term in ["Laplacian", "eigenvalue", "Measure", "integral", "ContDiff", "Topology", "Boundary"]:
        analytic_terms[term] = len(re.findall(rf"\b{term}\b", clean))

    # Extract all `#print axioms` targets
    axiom_targets = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", clean, flags=re.M)

    decls = parse_declarations(clean_lines)
    structs = parse_structures(clean_lines)

    audited = []
    counts = {
        "A_pure_algebraic_combinatorial": 0,
        "B_conditional_structural": 0,
        "C_decidable_arithmetic_cert": 0,
    }
    missing = []
    for target in axiom_targets:
        if target not in decls:
            missing.append(target)
            continue
        info = classify_theorem(decls[target])
        counts[info["category"]] += 1
        audited.append(info)

    # Structure audit notes
    struct_audit = []
    for st in structs:
        risk = "SAFE (pure algebraic / data container)"
        flagged_fields = []
        if st["full_name"].endswith("HelmholtzDoubleLayerData"):
            risk = "CONTAINS ANALYTIC THEOREMS AS FIELDS (NOT PROVED IN PURE-INIT LEAN)"
            flagged_fields = [
                "jump_int_re", "jump_int_im", "jump_ext_re", "jump_ext_im",
                "dnu_cont_re", "dnu_cont_im", "rellich_ext_unique", "green_schiffer_ext_zero",
            ]
        elif st["full_name"].endswith("SchifferMomentData"):
            risk = "CONTAINS INTEGRAL/POHOZAEV/CAUCHY-SCHWARZ IDENTITIES AS FIELDS (NOT PROVED IN PURE-INIT LEAN)"
            flagged_fields = [
                "hS_gt", "hS_ge_a1", "hCS_minus", "hQ_minus_ge_a1", "hCS_plus", "hParseval",
            ]
        struct_audit.append(
            {
                **st,
                "audit_status": risk,
                "flagged_analytic_fields": flagged_fields,
            }
        )

    payload = {
        "target_file": LEAN_FILE.name,
        "total_lines": len(clean_lines),
        "total_print_axioms": len(axiom_targets),
        "unresolved_print_axioms": missing,
        "category_counts": counts,
        "forbidden_token_counts": forbidden,
        "analytic_term_counts_pure_init": analytic_terms,
        "structures": struct_audit,
        "audited_theorems": audited,
    }

    AUDIT_JSON.parent.mkdir(parents=True, exist_ok=True)
    AUDIT_JSON.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")

    # Write Markdown audit report
    md = []
    md.append("# 逐定理与逐结构假设审计表（Pure-Init 层）\n")
    md.append(
        "> 本文档由 `scripts/audit_lean_claims.py` 自动扫描去注释后的 "
        "`Pompeiu_Complete_Formalization.lean` 生成，严格落实 `pompeiu_lean_gaps.md` P0 要求："
        "**绝不将纯代数引理、带解析黑箱假设的条件推论或 `decide` 整数不等式混称为“庞佩乌问题主定理已形式化”。**\n"
    )
    md.append("## 1. 总体分类统计（128 条 `#print axioms` 声明）\n")
    md.append("| 分类 | 条数 | 真实数学含义 |")
    md.append("|---|---:|---|")
    md.append(
        f"| **Class A**：纯代数 / 组合 / 有序域 / 抽象不动点引理 | **{counts['A_pure_algebraic_combinatorial']}** | "
        "在抽象 `OrderedField` 或 `Nat`/`Int` 上无黑箱假设自包含证毕（如加权 Cauchy–Schwarz、Banach 球不动点、Heron 因式分解、6 行椭球 SOS、矩形 `44/35`、3-adic 递推等） |"
    )
    md.append(
        f"| **Class B**：条件结构命题（含外部解析前提或 `structure` 字段） | **{counts['B_conditional_structural']}** | "
        "证明「若外部解析定理/结构字段成立 ⇒ 目标代数/谱不等式成立」；所依赖的 PDE/位势/正则性前提尚未在纯 `Init` 层证明 |"
    )
    md.append(
        f"| **Class C**：`decide` 整数 / 有理算术内核证书 | **{counts['C_decidable_arithmetic_cert']}** | "
        "在 Lean 内核对 Python `mpmath.iv` 认证脚本导出的通分后整数/有理不等式执行零公理 `decide` 核验；依赖 `mathlib_formalization/` 区间算术桥与外部脚本复算 |"
    )
    md.append(f"| **合计** | **{len(audited)}** | 禁用词扫描：`sorry={forbidden['sorry']}`, `admit={forbidden['admit']}`, `native_decide={forbidden['native_decide']}`, `axiom={forbidden['axiom']}` |\n")

    md.append("## 2. 逐 `structure` / `class` 夹带审计\n")
    md.append("| 结构名 | 行号 | 字段数 | 审计结论 | 含待证解析前提的字段 |")
    md.append("|---|---:|---:|---|---|")
    for st in struct_audit:
        ff = ", ".join(f"`{x}`" for x in st["flagged_analytic_fields"]) if st["flagged_analytic_fields"] else "无"
        md.append(f"| `{st['full_name']}` | {st['line']} | {st['field_count']} | {st['audit_status']} | {ff} |")
    md.append("")

    md.append("## 3. 全部 128 条 `#print axioms` 声明逐条清单\n")
    md.append("| # | 声明全名 | 行号 | 分类 | `decide` | 前提假设 / 来源说明 |")
    md.append("|---:|---|---:|---|---|---|")
    for idx, item in enumerate(audited, 1):
        cat_short = {
            "A_pure_algebraic_combinatorial": "Class A（纯代数/组合）",
            "B_conditional_structural": "Class B（条件推论）",
            "C_decidable_arithmetic_cert": "Class C（`decide` 内核证书）",
        }[item["category"]]
        notes = []
        if item["analytic_flags"]:
            notes.extend(f"`{f['pattern']}`" for f in item["analytic_flags"])
        elif item["category"] == "C_decidable_arithmetic_cert":
            notes.append(f"来源：`{item['external_source']}`")
        elif item["hypothesis_params"]:
            shown = ", ".join(f"`{h}`" for h in item["hypothesis_params"][:5])
            if len(item["hypothesis_params"]) > 5:
                shown += f" 等共 {len(item['hypothesis_params'])} 项假设"
            notes.append(shown)
        else:
            notes.append("无外部解析假设")
        md.append(
            f"| {idx} | `{item['full_name']}` | {item['line']} | {cat_short} | "
            f"{'是' if item['uses_decide'] else '否'} | {'; '.join(notes)} |"
        )

    AUDIT_MD.parent.mkdir(parents=True, exist_ok=True)
    AUDIT_MD.write_text("\n".join(md) + "\n", encoding="utf-8")
    print(f"Wrote {AUDIT_JSON} and {AUDIT_MD}")
    print(f"Counts: {counts}, total={len(audited)}, missing={missing}")
    print(f"Forbidden: {forbidden}")


if __name__ == "__main__":
    main()
