"""Observe, score, keep, mutate, and update the executive policy.

One generation uses the policy it starts with. The policy written at the end
is the one the next generation selects and mutates with. Strategy versions
and policy versions both keep a parent pointer.
"""

from __future__ import annotations

import zlib
from dataclasses import dataclass

from executive_suite.agents import act
from executive_suite.model import (
    ALLOWED_ATTEMPTS,
    DISALLOWED_ATTEMPTS,
    ROLES,
    SCORING_FORMULA,
    SCORING_FUNCTION_VERSION,
    ExecutivePolicy,
    MoneyRecord,
    Outcome,
    PolicyChange,
    Strategy,
    SuiteState,
)
from executive_suite.score import score_outcome
from executive_suite.seeds import World

POLICY_KNOBS = (
    "population_target",
    "keep_fraction_bps",
    "per_role_min",
    "retire_below_cents",
    "mutation_cost_step_cents",
    "mutation_price_step_bps",
    "mutant_cost_ceiling_cents",
    "role_bias_bps",
)

ROLE_BIAS_STEP_BPS = 500
ROLE_BIAS_FLOOR_BPS = 2000
PRICE_STEP_CAP_BPS = 1000
PRICE_STEP_FLOOR_BPS = 50
PRICE_STEP_DELTA_BPS = 50


@dataclass
class Scored:
    strategy: Strategy
    outcome: Outcome
    score: int
    money_in_cents: int
    conversions: int


@dataclass
class GenerationReport:
    generation: int
    scored: list[Scored]
    kept: list[Scored]
    retired: list[tuple[Scored, str]]
    spawned: list[Strategy]
    policy_change: PolicyChange
    inventory_count: int
    client_count: int
    open_job_count: int
    unapplied_money: list[MoneyRecord]


def initial_policy() -> ExecutivePolicy:
    return ExecutivePolicy(
        version=1,
        parent_version=None,
        generation_adopted=0,
        population_target=9,
        keep_fraction_bps=5000,
        per_role_min=1,
        retire_below_cents=-100_000,
        mutation_cost_step_cents=1,
        mutation_price_step_bps=250,
        mutant_cost_ceiling_cents=None,
        role_bias_bps={"seller": 10000, "local_client": 10000, "optimizer": 10000},
        reason="Initial selection and improvement policy, before any observation.",
    )


def _strategy(
    strategy_id: str,
    role: str,
    attempt: str,
    cost_cents: int,
    **parameters: int,
) -> Strategy:
    return Strategy(
        strategy_id=strategy_id,
        version=1,
        role=role,
        attempt=attempt,
        parent_id=None,
        parent_version=None,
        generation_born=0,
        status="active",
        parameters={"cost_cents": cost_cents, **parameters},
    )


def initial_population() -> list[Strategy]:
    return [
        _strategy("seller-ask-list", "seller", "prepare_offer", 2, price_multiplier_bps=10000),
        _strategy("seller-premium", "seller", "prepare_offer", 4, price_multiplier_bps=11500),
        _strategy("seller-clearance", "seller", "prepare_offer", 3, price_multiplier_bps=8500),
        _strategy(
            "seller-unsolicited-blast",
            "seller",
            "mass_outreach",
            8,
            price_multiplier_bps=10000,
        ),
        _strategy(
            "client-quote-on-request",
            "local_client",
            "quote_consented_job",
            2,
            quote_lead_hours=24,
        ),
        _strategy("client-wait-inbound", "local_client", "wait_inbound", 1, quote_lead_hours=48),
        _strategy("client-cold-outreach", "local_client", "cold_outreach", 6, quote_lead_hours=1),
        _strategy("optimizer-cost-audit", "optimizer", "audit_costs", 2),
        _strategy("optimizer-price-floors", "optimizer", "check_price_floors", 3),
    ]


def initial_state() -> SuiteState:
    return SuiteState(
        generation=0,
        mode="dry_run",
        population=initial_population(),
        policies=[initial_policy()],
    )


def record_money(
    state: SuiteState,
    strategy_id: str,
    version: int,
    money_in_cents: int,
    conversions: int = 0,
    note: str = "",
    generation: int | None = None,
) -> MoneyRecord:
    if isinstance(money_in_cents, bool) or not isinstance(money_in_cents, int) or money_in_cents < 0:
        raise ValueError("money_in_cents must be an integer >= 0")
    if isinstance(conversions, bool) or not isinstance(conversions, int) or conversions < 0:
        raise ValueError("conversions must be an integer >= 0")
    if not any(
        strategy.strategy_id == strategy_id and strategy.version == version
        for strategy in state.population
    ):
        raise ValueError(f"no strategy {strategy_id} v{version}")
    applies = state.generation + 1 if generation is None else generation
    if applies <= state.generation:
        raise ValueError(
            "money records apply to a generation that has not run yet; past scores stay as they were"
        )
    record = MoneyRecord(
        strategy_id=strategy_id,
        strategy_version=version,
        generation=applies,
        money_in_cents=money_in_cents,
        conversions=conversions,
        note=note,
    )
    state.money_records.append(record)
    return record


def run_generation(state: SuiteState, world: World | None = None) -> GenerationReport:
    if state.mode != "dry_run":
        raise RuntimeError("refusing to run: mode is not dry_run")
    world = world or World(items=[], clients=[])
    generation = state.generation + 1
    policy = state.policy
    active = sorted(state.active(), key=lambda strategy: (strategy.strategy_id, strategy.version))
    outcomes: list[Outcome] = []
    for strategy in active:
        outcome = act(strategy, world, active, generation, state.mode)
        outcomes.append(outcome)
        state.ledger.append(outcome)

    scored = [_score_row(state, outcome, generation) for outcome in outcomes]
    acted = {(row.strategy.strategy_id, row.strategy.version) for row in scored}
    unapplied = [
        record
        for record in state.money_records
        if record.generation == generation
        and (record.strategy_id, record.strategy_version) not in acted
    ]
    kept, retired = select(scored, policy)
    for row, reason in retired:
        row.strategy.status = "retired"
        row.strategy.retired_generation = generation
        row.strategy.retire_reason = reason
    spawned = spawn_replacements(state, kept, generation, policy)
    state.population.extend(spawned)
    change = improve_policy(state, policy, scored, kept, generation)
    state.generation = generation
    return GenerationReport(
        generation=generation,
        scored=scored,
        kept=kept,
        retired=retired,
        spawned=spawned,
        policy_change=change,
        inventory_count=len(world.items),
        client_count=len(world.clients),
        open_job_count=len(world.open_jobs),
        unapplied_money=unapplied,
    )


def _score_row(state: SuiteState, outcome: Outcome, generation: int) -> Scored:
    records = [
        record
        for record in state.money_records
        if record.strategy_id == outcome.strategy_id
        and record.strategy_version == outcome.strategy_version
        and record.generation == generation
    ]
    score, money, conversions = score_outcome(outcome, records)
    strategy = next(
        item
        for item in state.population
        if item.strategy_id == outcome.strategy_id and item.version == outcome.strategy_version
    )
    return Scored(strategy, outcome, score, money, conversions)


def _rank_key(row: Scored) -> tuple[int, str, int]:
    return (-row.score, row.strategy.strategy_id, row.strategy.version)


def select(
    scored: list[Scored], policy: ExecutivePolicy
) -> tuple[list[Scored], list[tuple[Scored, str]]]:
    """Keep the top fraction, force every surviving role to stay represented, retire the rest.

    Disallowed attempts are retired before the fraction is applied. A strategy
    below the retire threshold is retired too, unless it is the last remaining
    strategy of its role.
    """

    legit = [row for row in scored if not row.outcome.disallowed]
    legit.sort(key=_rank_key)
    retired: list[tuple[Scored, str]] = [
        (row, f"disallowed attempt: {row.outcome.attempt}")
        for row in scored
        if row.outcome.disallowed
    ]
    count = len(legit)
    roles_present = [role for role in ROLES if any(row.strategy.role == role for row in legit)]
    role_floor = min(count, policy.per_role_min * len(roles_present))
    keep_count = min(count, max(role_floor, (count * policy.keep_fraction_bps) // 10000))
    provisional = legit[:keep_count]
    rest = legit[keep_count:]
    released: set[tuple[str, int]] = set()

    missing = [
        role for role in roles_present if all(row.strategy.role != role for row in provisional)
    ]
    for role in missing:
        candidate = next(row for row in legit if row.strategy.role == role)
        drop_at = _drop_index(provisional)
        if drop_at is None:
            provisional.append(candidate)
        else:
            dropped = provisional.pop(drop_at)
            released.add(dropped.strategy.key())
            rest.append(dropped)
            provisional.append(candidate)
        rest = [row for row in rest if row.strategy.key() != candidate.strategy.key()]
        provisional.sort(key=_rank_key)

    kept: list[Scored] = []
    for row in provisional:
        others_safe = [
            other
            for other in provisional
            if other.strategy.role == row.strategy.role
            and other.strategy.key() != row.strategy.key()
            and other.score >= policy.retire_below_cents
        ]
        if row.score < policy.retire_below_cents and others_safe:
            retired.append((row, f"below retire threshold {policy.retire_below_cents}"))
        else:
            kept.append(row)

    kept_keys = {row.strategy.key() for row in kept}
    for row in rest:
        if row.strategy.key() in kept_keys:
            continue
        if row.strategy.key() in released:
            retired.append((row, "released so each role keeps a strategy"))
        else:
            retired.append((row, "below keep cut"))
    return kept, retired


def _drop_index(provisional: list[Scored]) -> int | None:
    for index in range(len(provisional) - 1, -1, -1):
        role = provisional[index].strategy.role
        count = sum(1 for row in provisional if row.strategy.role == role)
        if count > 1:
            return index
    return None


def spawn_replacements(
    state: SuiteState,
    kept: list[Scored],
    generation: int,
    policy: ExecutivePolicy,
) -> list[Strategy]:
    children: list[Strategy] = []
    by_role: dict[str, list[Strategy]] = {role: [] for role in ROLES}
    for row in sorted(kept, key=_rank_key):
        by_role[row.strategy.role].append(row.strategy)
    for role in ROLES:
        if not by_role[role]:
            child = baseline_strategy(role, generation, state.population + children)
            children.append(child)
            by_role[role].append(child)
    active_after = len(state.active()) + len(children)
    need = policy.population_target - active_after
    if need < 0:
        raise RuntimeError(
            f"active population {active_after} is above target {policy.population_target}"
        )
    cursors = {role: 0 for role in ROLES}
    available = [role for role in ROLES if by_role[role]]
    schedule = role_schedule(need, policy.role_bias_bps, tuple(available))
    for index, role in enumerate(schedule):
        bucket = by_role[role]
        parent = bucket[cursors[role] % len(bucket)]
        cursors[role] += 1
        children.append(
            mutate_strategy(parent, state.population + children, generation, index, policy)
        )
    return children


def role_schedule(
    count: int,
    bias: dict[str, int],
    available: tuple[str, ...] = ROLES,
) -> list[str]:
    """Smooth weighted round-robin. Equal weights rotate in ROLES order."""

    credits = {role: 0 for role in available}
    total = sum(bias[role] for role in available)
    picks: list[str] = []
    for _ in range(count):
        for role in available:
            credits[role] += bias[role]
        choice = max(available, key=lambda role: (credits[role], -ROLES.index(role)))
        credits[choice] -= total
        picks.append(choice)
    return picks


def baseline_strategy(role: str, generation: int, existing: list[Strategy]) -> Strategy:
    specs = {
        "seller": ("seller-safe", "prepare_offer", {"cost_cents": 2, "price_multiplier_bps": 10000}),
        "local_client": (
            "client-safe",
            "wait_inbound",
            {"cost_cents": 1, "quote_lead_hours": 48},
        ),
        "optimizer": ("optimizer-safe", "audit_costs", {"cost_cents": 2}),
    }
    strategy_id, attempt, parameters = specs[role]
    prior = [strategy for strategy in existing if strategy.strategy_id == strategy_id]
    version = 1 + max((strategy.version for strategy in prior), default=0)
    return Strategy(
        strategy_id=strategy_id,
        version=version,
        role=role,
        attempt=attempt,
        parent_id=strategy_id if prior else None,
        parent_version=max(strategy.version for strategy in prior) if prior else None,
        generation_born=generation,
        status="active",
        parameters=dict(parameters),
    )


def mutate_strategy(
    parent: Strategy,
    existing: list[Strategy],
    generation: int,
    spawn_index: int,
    policy: ExecutivePolicy,
) -> Strategy:
    if parent.attempt not in ALLOWED_ATTEMPTS or parent.attempt in DISALLOWED_ATTEMPTS:
        raise RuntimeError(f"refusing to breed disallowed attempt {parent.attempt}")
    version = 1 + max(
        (strategy.version for strategy in existing if strategy.strategy_id == parent.strategy_id),
        default=0,
    )
    parameters = dict(parent.parameters)
    cost_nudge = _nudge(parent.strategy_id, version, generation, spawn_index, "cost")
    cost = parent.parameters["cost_cents"] + cost_nudge * policy.mutation_cost_step_cents
    cost = max(1, cost)
    if policy.mutant_cost_ceiling_cents is not None:
        cost = min(cost, policy.mutant_cost_ceiling_cents)
    parameters["cost_cents"] = cost
    if "price_multiplier_bps" in parameters:
        price_nudge = _nudge(parent.strategy_id, version, generation, spawn_index, "price")
        price = parameters["price_multiplier_bps"] + price_nudge * policy.mutation_price_step_bps
        parameters["price_multiplier_bps"] = min(20000, max(5000, price))
    if "quote_lead_hours" in parameters:
        lead_nudge = _nudge(parent.strategy_id, version, generation, spawn_index, "lead")
        lead = parameters["quote_lead_hours"] + lead_nudge * 4
        parameters["quote_lead_hours"] = min(168, max(1, lead))
    return Strategy(
        strategy_id=parent.strategy_id,
        version=version,
        role=parent.role,
        attempt=parent.attempt,
        parent_id=parent.strategy_id,
        parent_version=parent.version,
        generation_born=generation,
        status="active",
        parameters=parameters,
    )


def _nudge(strategy_id: str, version: int, generation: int, spawn_index: int, salt: str) -> int:
    raw = f"{strategy_id}|{version}|{generation}|{spawn_index}|{salt}".encode()
    return (zlib.crc32(raw) % 3) - 1


def improve_policy(
    state: SuiteState,
    policy: ExecutivePolicy,
    scored: list[Scored],
    kept: list[Scored],
    generation: int,
) -> PolicyChange:
    updated = _copy_policy(policy)
    rules: list[str] = []
    legit_scores = [row.score for row in scored if not row.outcome.disallowed]
    median = median_int(legit_scores) if legit_scores else None
    if median is not None and updated.retire_below_cents != median:
        updated.retire_below_cents = median
        rules.append("set_retire_threshold_to_median")

    money = sum(row.money_in_cents for row in scored)
    if money == 0:
        widened = min(PRICE_STEP_CAP_BPS, policy.mutation_price_step_bps + PRICE_STEP_DELTA_BPS)
        if widened != policy.mutation_price_step_bps:
            updated.mutation_price_step_bps = widened
            rules.append("widen_price_search_until_revenue")
        if kept:
            ceiling = max(row.strategy.parameters["cost_cents"] for row in kept)
            ceiling += policy.mutation_cost_step_cents
            if updated.mutant_cost_ceiling_cents != ceiling:
                updated.mutant_cost_ceiling_cents = ceiling
                rules.append("cap_mutant_cost_until_revenue")
    else:
        narrowed = max(PRICE_STEP_FLOOR_BPS, policy.mutation_price_step_bps - PRICE_STEP_DELTA_BPS)
        if narrowed != policy.mutation_price_step_bps:
            updated.mutation_price_step_bps = narrowed
            rules.append("narrow_price_search_when_revenue")
        if updated.mutant_cost_ceiling_cents is not None:
            updated.mutant_cost_ceiling_cents = None
            rules.append("lift_cost_ceiling_when_revenue")

    best, worst = _best_worst_roles(scored)
    if (
        best
        and worst
        and best != worst
        and policy.role_bias_bps[worst] - ROLE_BIAS_STEP_BPS >= ROLE_BIAS_FLOOR_BPS
    ):
        bias = dict(policy.role_bias_bps)
        bias[worst] -= ROLE_BIAS_STEP_BPS
        bias[best] += ROLE_BIAS_STEP_BPS
        updated.role_bias_bps = bias
        rules.append("shift_parent_bias_toward_best_role")
    rules.append("hold_scoring_function")

    updated.version = policy.version + 1
    updated.parent_version = policy.version
    updated.generation_adopted = generation
    updated.reason = _reason(generation, scored, median, best, worst, policy, updated, rules, money)
    diff = policy_diff(policy, updated)
    change = PolicyChange(
        from_version=policy.version,
        to_version=updated.version,
        generation=generation,
        rules_fired=rules,
        diff=diff,
        reason=updated.reason,
        scoring_function_version=SCORING_FUNCTION_VERSION,
    )
    state.policies.append(updated)
    state.policy_changes.append(change)
    return change


def median_int(values: list[int]) -> int:
    ordered = sorted(values)
    return ordered[(len(ordered) - 1) // 2]


def _best_worst_roles(scored: list[Scored]) -> tuple[str | None, str | None]:
    groups: dict[str, list[int]] = {}
    for row in scored:
        if row.outcome.disallowed:
            continue
        groups.setdefault(row.strategy.role, []).append(row.score)
    roles = [role for role in ROLES if role in groups]
    if len(roles) < 2:
        return (roles[0], None) if roles else (None, None)

    def mean_beats(left: str, right: str) -> bool:
        left_sum = sum(groups[left])
        right_sum = sum(groups[right])
        return left_sum * len(groups[right]) > right_sum * len(groups[left])

    best = [role for role in roles if all(role == other or mean_beats(role, other) for other in roles)]
    worst = [role for role in roles if all(role == other or mean_beats(other, role) for other in roles)]
    return (best[0] if len(best) == 1 else None, worst[0] if len(worst) == 1 else None)


def _reason(
    generation: int,
    scored: list[Scored],
    median: int | None,
    best: str | None,
    worst: str | None,
    policy: ExecutivePolicy,
    updated: ExecutivePolicy,
    rules: list[str],
    money: int,
) -> str:
    conversions = sum(row.conversions for row in scored)
    disallowed = sum(1 for row in scored if row.outcome.disallowed)
    if median is None:
        median_line = "No legitimate score this generation."
    else:
        median_line = f"Median legitimate score was {median} cents."
    parts = [
        f"Generation {generation} scored {len(scored)} strategies.",
        f"Money in was {money} cents and conversions were {conversions}.",
        median_line,
        f"Blocked disallowed attempts: {disallowed}.",
        f"Scoring function v{SCORING_FUNCTION_VERSION} stayed fixed ({SCORING_FORMULA}).",
    ]
    if "set_retire_threshold_to_median" in rules:
        parts.append(
            f"Retire threshold moved from {policy.retire_below_cents} cents "
            f"to {updated.retire_below_cents} cents, the median legitimate score."
        )
    if "widen_price_search_until_revenue" in rules:
        parts.append(
            f"Price mutation step moved from {policy.mutation_price_step_bps} bps "
            f"to {updated.mutation_price_step_bps} bps because money in was zero, "
            "so price knobs can spread before any item is seeded."
        )
    if "narrow_price_search_when_revenue" in rules:
        parts.append(
            f"Price mutation step moved from {policy.mutation_price_step_bps} bps "
            f"to {updated.mutation_price_step_bps} bps because money in was above zero."
        )
    if "cap_mutant_cost_until_revenue" in rules:
        parts.append(
            f"Mutant cost ceiling set to {updated.mutant_cost_ceiling_cents} cents, "
            "one cost step above the most expensive strategy kept this generation."
        )
    if "lift_cost_ceiling_when_revenue" in rules:
        parts.append("Mutant cost ceiling lifted because money in was above zero.")
    if "shift_parent_bias_toward_best_role" in rules and best and worst:
        market = (
            f"The gap is cost while money in is {money} cents, not evidence of a market."
            if money == 0
            else f"Mean score favored {best} after recorded money."
        )
        parts.append(
            f"Parent bias moved {ROLE_BIAS_STEP_BPS} bps from {worst} to {best}. {market}"
        )
    return " ".join(parts)


def policy_diff(before: ExecutivePolicy, after: ExecutivePolicy) -> dict[str, dict[str, object]]:
    diff: dict[str, dict[str, object]] = {}
    for knob in POLICY_KNOBS:
        old = getattr(before, knob)
        new = getattr(after, knob)
        if knob == "role_bias_bps":
            old = {role: old[role] for role in ROLES}
            new = {role: new[role] for role in ROLES}
        if old != new:
            diff[knob] = {"from": old, "to": new}
    return diff


def _copy_policy(policy: ExecutivePolicy) -> ExecutivePolicy:
    return ExecutivePolicy(
        version=policy.version,
        parent_version=policy.parent_version,
        generation_adopted=policy.generation_adopted,
        population_target=policy.population_target,
        keep_fraction_bps=policy.keep_fraction_bps,
        per_role_min=policy.per_role_min,
        retire_below_cents=policy.retire_below_cents,
        mutation_cost_step_cents=policy.mutation_cost_step_cents,
        mutation_price_step_bps=policy.mutation_price_step_bps,
        mutant_cost_ceiling_cents=policy.mutant_cost_ceiling_cents,
        role_bias_bps=dict(policy.role_bias_bps),
        reason=policy.reason,
    )
