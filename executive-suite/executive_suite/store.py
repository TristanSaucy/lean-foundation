"""JSON state so a later generation can continue from an earlier one."""

from __future__ import annotations

import json
from pathlib import Path

from executive_suite.model import (
    ROLES,
    ExecutivePolicy,
    MoneyRecord,
    Offer,
    Outcome,
    PolicyChange,
    Strategy,
    SuiteState,
)


def save_state(path: Path, state: SuiteState) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(state_to_dict(state), indent=2) + "\n", encoding="utf-8")


def load_state(path: Path) -> SuiteState:
    return state_from_dict(json.loads(path.read_text(encoding="utf-8")))


def state_to_dict(state: SuiteState) -> dict:
    return {
        "generation": state.generation,
        "mode": state.mode,
        "population": [_strategy_dict(strategy) for strategy in state.population],
        "ledger": [_outcome_dict(outcome) for outcome in state.ledger],
        "money_records": [_money_dict(record) for record in state.money_records],
        "policies": [_policy_dict(policy) for policy in state.policies],
        "policy_changes": [_change_dict(change) for change in state.policy_changes],
    }


def state_from_dict(data: dict) -> SuiteState:
    return SuiteState(
        generation=data["generation"],
        mode=data["mode"],
        population=[_strategy_from(item) for item in data["population"]],
        ledger=[_outcome_from(item) for item in data["ledger"]],
        money_records=[MoneyRecord(**item) for item in data["money_records"]],
        policies=[_policy_from(item) for item in data["policies"]],
        policy_changes=[_change_from(item) for item in data["policy_changes"]],
    )


def _strategy_dict(strategy: Strategy) -> dict:
    return {
        "strategy_id": strategy.strategy_id,
        "version": strategy.version,
        "role": strategy.role,
        "attempt": strategy.attempt,
        "parent_id": strategy.parent_id,
        "parent_version": strategy.parent_version,
        "generation_born": strategy.generation_born,
        "status": strategy.status,
        "parameters": dict(strategy.parameters),
        "retired_generation": strategy.retired_generation,
        "retire_reason": strategy.retire_reason,
    }


def _strategy_from(data: dict) -> Strategy:
    return Strategy(**data)


def _outcome_dict(outcome: Outcome) -> dict:
    return {
        "generation": outcome.generation,
        "strategy_id": outcome.strategy_id,
        "strategy_version": outcome.strategy_version,
        "role": outcome.role,
        "attempt": outcome.attempt,
        "money_in_cents": outcome.money_in_cents,
        "conversions": outcome.conversions,
        "cost_cents": outcome.cost_cents,
        "disallowed": outcome.disallowed,
        "contacted": outcome.contacted,
        "charged": outcome.charged,
        "detail": outcome.detail,
        "seed_refs": list(outcome.seed_refs),
        "offers": [
            {
                "ref": offer.ref,
                "kind": offer.kind,
                "quoted_price_cents": offer.quoted_price_cents,
                "currency": offer.currency,
                "note": offer.note,
            }
            for offer in outcome.offers
        ],
        "mode": outcome.mode,
        "source": outcome.source,
    }


def _outcome_from(data: dict) -> Outcome:
    raw = dict(data)
    offers = [Offer(**offer) for offer in raw.pop("offers")]
    return Outcome(offers=offers, **raw)


def _money_dict(record: MoneyRecord) -> dict:
    return {
        "strategy_id": record.strategy_id,
        "strategy_version": record.strategy_version,
        "generation": record.generation,
        "money_in_cents": record.money_in_cents,
        "conversions": record.conversions,
        "note": record.note,
        "source": record.source,
    }


def _policy_dict(policy: ExecutivePolicy) -> dict:
    return {
        "version": policy.version,
        "parent_version": policy.parent_version,
        "generation_adopted": policy.generation_adopted,
        "population_target": policy.population_target,
        "keep_fraction_bps": policy.keep_fraction_bps,
        "per_role_min": policy.per_role_min,
        "retire_below_cents": policy.retire_below_cents,
        "mutation_cost_step_cents": policy.mutation_cost_step_cents,
        "mutation_price_step_bps": policy.mutation_price_step_bps,
        "mutant_cost_ceiling_cents": policy.mutant_cost_ceiling_cents,
        "role_bias_bps": {role: policy.role_bias_bps[role] for role in ROLES},
        "reason": policy.reason,
    }


def _policy_from(data: dict) -> ExecutivePolicy:
    return ExecutivePolicy(**data)


def _change_dict(change: PolicyChange) -> dict:
    return {
        "from_version": change.from_version,
        "to_version": change.to_version,
        "generation": change.generation,
        "rules_fired": list(change.rules_fired),
        "diff": change.diff,
        "reason": change.reason,
        "scoring_function_version": change.scoring_function_version,
    }


def _change_from(data: dict) -> PolicyChange:
    return PolicyChange(**data)
