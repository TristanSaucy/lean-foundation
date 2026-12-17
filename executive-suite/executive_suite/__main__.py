"""Command line for one dry-run generation.

From the repository root:

    PYTHONPATH=executive-suite python3 -m executive_suite run --generations 1

Live charges, outreach, and payments are refused.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from executive_suite.executive import initial_state, record_money, run_generation
from executive_suite.model import SuiteState
from executive_suite.report import render_report, report_dict
from executive_suite.seeds import SeedError, load_world
from executive_suite.store import load_state, save_state


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="executive_suite", description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    run_parser = sub.add_parser("run", help="run one or more dry-run generations")
    run_parser.add_argument("--generations", type=int, default=1)
    run_parser.add_argument("--inventory", type=Path)
    run_parser.add_argument("--clients", type=Path)
    run_parser.add_argument("--state", type=Path)
    run_parser.add_argument("--json", action="store_true")
    run_parser.add_argument(
        "--live",
        action="store_true",
        help="refused: this suite does not charge, contact, or pay anyone",
    )

    record_parser = sub.add_parser("record", help="file real money against a strategy")
    record_parser.add_argument("--state", type=Path, required=True)
    record_parser.add_argument("--strategy", required=True)
    record_parser.add_argument("--version", type=int, required=True)
    record_parser.add_argument("--money-cents", type=int, required=True)
    record_parser.add_argument("--conversions", type=int, default=0)
    record_parser.add_argument("--note", default="")
    record_parser.add_argument("--generation", type=int)

    show_parser = sub.add_parser("show", help="print the current policy and active strategies")
    show_parser.add_argument("--state", type=Path, required=True)

    args = parser.parse_args(argv)
    try:
        if args.command == "run":
            return _run(args)
        if args.command == "record":
            return _record(args)
        if args.command == "show":
            return _show(args)
    except (SeedError, ValueError, RuntimeError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    print(f"unknown command {args.command}", file=sys.stderr)
    return 2


def _run(args: argparse.Namespace) -> int:
    if args.live:
        print(
            "Live charges, outreach, and payments are not part of this suite. "
            "Seed inventory and clients, run another dry-run generation, and file "
            "real money with `record` after you make the sale or finish the job yourself.",
            file=sys.stderr,
        )
        return 2
    if args.generations < 1:
        print("--generations must be >= 1", file=sys.stderr)
        return 2
    state = _load_or_new(args.state)
    world = load_world(args.inventory, args.clients)
    reports = [run_generation(state, world) for _ in range(args.generations)]
    if args.state is not None:
        save_state(args.state, state)
    if args.json:
        print(json.dumps([report_dict(report) for report in reports], indent=2))
    else:
        print("\n".join(render_report(report).rstrip("\n") for report in reports))
    return 0


def _record(args: argparse.Namespace) -> int:
    state = load_state(args.state)
    record = record_money(
        state,
        strategy_id=args.strategy,
        version=args.version,
        money_in_cents=args.money_cents,
        conversions=args.conversions,
        note=args.note,
        generation=args.generation,
    )
    save_state(args.state, state)
    print(
        f"recorded {record.money_in_cents} cents and {record.conversions} conversions "
        f"for {record.strategy_id} v{record.strategy_version} on generation {record.generation}"
    )
    return 0


def _show(args: argparse.Namespace) -> int:
    state = load_state(args.state)
    print(_show_text(state))
    return 0


def _show_text(state: SuiteState) -> str:
    policy = state.policy
    lines = [
        f"generation_completed: {state.generation}",
        f"mode: {state.mode}",
        f"policy: v{policy.version} parent={policy.parent_version}",
        f"retire_below_cents: {policy.retire_below_cents}",
        f"mutation_price_step_bps: {policy.mutation_price_step_bps}",
        f"mutant_cost_ceiling_cents: {policy.mutant_cost_ceiling_cents}",
        f"role_bias_bps: {json.dumps({role: policy.role_bias_bps[role] for role in ('seller', 'local_client', 'optimizer')}, sort_keys=True)}",
        f"reason: {policy.reason}",
        "active:",
    ]
    for strategy in sorted(state.active(), key=lambda item: (item.strategy_id, item.version)):
        lines.append(
            f"  {strategy.strategy_id} v{strategy.version} {strategy.role} "
            f"attempt={strategy.attempt} cost={strategy.parameters['cost_cents']}"
        )
    return "\n".join(lines)


def _load_or_new(path: Path | None) -> SuiteState:
    if path is None or not path.exists():
        return initial_state()
    return load_state(path)


if __name__ == "__main__":
    raise SystemExit(main())
