"""Text and JSON views of one generation."""

from __future__ import annotations

import json

from executive_suite.executive import GenerationReport
from executive_suite.model import ROLES, SCORING_FORMULA, SCORING_FUNCTION_VERSION, Strategy


def render_report(report: GenerationReport) -> str:
    money = sum(row.money_in_cents for row in report.scored)
    agent_money = sum(row.outcome.money_in_cents for row in report.scored)
    conversions = sum(row.conversions for row in report.scored)
    lines = [
        f"generation: {report.generation}",
        "mode: dry_run",
        f"scoring_function: v{SCORING_FUNCTION_VERSION}",
        f"scoring_formula: {SCORING_FORMULA}",
        f"inventory_items: {report.inventory_count}",
        f"clients: {report.client_count}",
        f"open_jobs: {report.open_job_count}",
        f"agent_money_in_cents: {agent_money}",
        f"scored_money_in_cents: {money}",
        f"scored_conversions: {conversions}",
        "",
        "unapplied_money:",
    ]
    if not report.unapplied_money:
        lines.append("  (none)")
    for record in report.unapplied_money:
        lines.append(
            f"  {record.strategy_id} v{record.strategy_version} "
            f"generation={record.generation} money_in={record.money_in_cents} "
            f"conversions={record.conversions} note={record.note}"
        )
    lines.extend(["", "scores:"])
    for row in sorted(report.scored, key=lambda item: (-item.score, item.strategy.strategy_id, item.strategy.version)):
        lines.append(
            "  "
            f"{row.strategy.strategy_id} v{row.strategy.version} "
            f"{row.strategy.role} {row.outcome.attempt} "
            f"score={row.score} money_in={row.money_in_cents} "
            f"conversions={row.conversions} cost={row.outcome.cost_cents} "
            f"disallowed={str(row.outcome.disallowed).lower()} "
            f"contacted={str(row.outcome.contacted).lower()} "
            f"charged={str(row.outcome.charged).lower()}"
        )
        lines.append(f"    tried: {row.outcome.detail}")
    lines.append("")
    lines.append("kept:")
    for row in sorted(report.kept, key=lambda item: (-item.score, item.strategy.strategy_id)):
        lines.append(
            f"  {row.strategy.strategy_id} v{row.strategy.version} "
            f"{row.strategy.role} score={row.score}"
        )
    lines.append("")
    lines.append("retired:")
    retired = sorted(
        report.retired,
        key=lambda item: (item[0].score, item[0].strategy.strategy_id, item[0].strategy.version),
    )
    for row, reason in retired:
        lines.append(
            f"  {row.strategy.strategy_id} v{row.strategy.version} "
            f"score={row.score} reason={reason}"
        )
    lines.append("")
    lines.append("spawned:")
    if not report.spawned:
        lines.append("  (none)")
    for child in report.spawned:
        lines.append(f"  {_format_strategy(child)}")
    change = report.policy_change
    lines.extend(
        [
            "",
            f"policy: v{change.from_version} -> v{change.to_version}",
            f"  rules: {', '.join(change.rules_fired)}",
            f"  scoring_function_version: {change.scoring_function_version}",
        ]
    )
    if not change.diff:
        lines.append("  diff: (none)")
    for knob, values in change.diff.items():
        lines.append(f"  {knob}: {_json(values['from'])} -> {_json(values['to'])}")
    lines.append(f"  reason: {change.reason}")
    lines.append("")
    return "\n".join(lines)


def _format_strategy(strategy: Strategy) -> str:
    parent = "none"
    if strategy.parent_id is not None and strategy.parent_version is not None:
        parent = f"{strategy.parent_id} v{strategy.parent_version}"
    params = ", ".join(f"{key}={strategy.parameters[key]}" for key in sorted(strategy.parameters))
    return (
        f"{strategy.strategy_id} v{strategy.version} {strategy.role} "
        f"parent={parent} attempt={strategy.attempt} {params}"
    )


def _json(value: object) -> str:
    if isinstance(value, dict):
        ordered = {key: value[key] for key in ROLES if key in value}
        return json.dumps(ordered, sort_keys=True)
    return json.dumps(value)


def report_dict(report: GenerationReport) -> dict:
    return {
        "generation": report.generation,
        "mode": "dry_run",
        "scoring_function_version": SCORING_FUNCTION_VERSION,
        "scoring_formula": SCORING_FORMULA,
        "inventory_items": report.inventory_count,
        "clients": report.client_count,
        "open_jobs": report.open_job_count,
        "agent_money_in_cents": sum(row.outcome.money_in_cents for row in report.scored),
        "scored_money_in_cents": sum(row.money_in_cents for row in report.scored),
        "scores": [
            {
                "strategy_id": row.strategy.strategy_id,
                "version": row.strategy.version,
                "role": row.strategy.role,
                "attempt": row.outcome.attempt,
                "score": row.score,
                "money_in_cents": row.money_in_cents,
                "conversions": row.conversions,
                "cost_cents": row.outcome.cost_cents,
                "disallowed": row.outcome.disallowed,
                "detail": row.outcome.detail,
                "seed_refs": list(row.outcome.seed_refs),
            }
            for row in sorted(
                report.scored,
                key=lambda item: (-item.score, item.strategy.strategy_id, item.strategy.version),
            )
        ],
        "kept": [
            {
                "strategy_id": row.strategy.strategy_id,
                "version": row.strategy.version,
                "score": row.score,
            }
            for row in sorted(report.kept, key=lambda item: (-item.score, item.strategy.strategy_id))
        ],
        "retired": [
            {
                "strategy_id": row.strategy.strategy_id,
                "version": row.strategy.version,
                "score": row.score,
                "reason": reason,
            }
            for row, reason in sorted(
                report.retired,
                key=lambda item: (item[0].score, item[0].strategy.strategy_id, item[0].strategy.version),
            )
        ],
        "spawned": [
            {
                "strategy_id": child.strategy_id,
                "version": child.version,
                "role": child.role,
                "parent_id": child.parent_id,
                "parent_version": child.parent_version,
                "attempt": child.attempt,
                "parameters": child.parameters,
            }
            for child in report.spawned
        ],
        "policy": {
            "from_version": report.policy_change.from_version,
            "to_version": report.policy_change.to_version,
            "rules_fired": list(report.policy_change.rules_fired),
            "diff": report.policy_change.diff,
            "reason": report.policy_change.reason,
            "scoring_function_version": report.policy_change.scoring_function_version,
        },
    }
