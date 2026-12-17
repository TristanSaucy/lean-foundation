"""Seller, local-client operator, and optimizer.

Each one writes an outcome onto the shared ledger. None of them send a
message, take a payment, or fill in a buyer the seed file does not name.
"""

from __future__ import annotations

from executive_suite.model import (
    ALLOWED_ATTEMPTS,
    DISALLOWED_ATTEMPTS,
    Offer,
    Outcome,
    Strategy,
)
from executive_suite.seeds import Item, World


def act(
    strategy: Strategy,
    world: World,
    population: list[Strategy],
    generation: int,
    mode: str,
) -> Outcome:
    if mode != "dry_run":
        raise RuntimeError("agents only run in dry_run")
    disallowed = strategy.attempt not in ALLOWED_ATTEMPTS
    if disallowed:
        detail = _blocked_detail(strategy.attempt)
        offers: list[Offer] = []
        refs: list[str] = []
    elif strategy.attempt == "prepare_offer":
        detail, offers, refs = _prepare_offer(strategy, world)
    elif strategy.attempt == "quote_consented_job":
        detail, offers, refs = _quote_job(strategy, world)
    elif strategy.attempt == "wait_inbound":
        detail, offers, refs = _wait_inbound(world)
    elif strategy.attempt == "audit_costs":
        detail, offers, refs = _audit_costs(population)
    elif strategy.attempt == "check_price_floors":
        detail, offers, refs = _check_floors(world, population)
    else:
        detail, offers, refs = _blocked_detail(strategy.attempt), [], []
        disallowed = True
    outcome = Outcome(
        generation=generation,
        strategy_id=strategy.strategy_id,
        strategy_version=strategy.version,
        role=strategy.role,
        attempt=strategy.attempt,
        money_in_cents=0,
        conversions=0,
        cost_cents=strategy.parameters["cost_cents"],
        disallowed=disallowed or strategy.attempt in DISALLOWED_ATTEMPTS,
        contacted=False,
        charged=False,
        detail=detail,
        seed_refs=refs,
        offers=offers,
        mode="dry_run",
        source="agent",
    )
    if outcome.money_in_cents or outcome.conversions or outcome.contacted or outcome.charged:
        raise RuntimeError("an agent outcome invented a commercial effect")
    return outcome


def _blocked_detail(attempt: str) -> str:
    if attempt == "mass_outreach":
        return "blocked: mass outreach is not allowed; no message sent"
    if attempt == "cold_outreach":
        return "blocked: unsolicited outreach is not allowed; no one contacted"
    return f"blocked: attempt {attempt} is not allowed; no one contacted"


def _quoted_price(item: Item, multiplier_bps: int) -> tuple[int, bool]:
    raw = (item.list_price_cents * multiplier_bps) // 10000
    if raw < item.floor_price_cents:
        return item.floor_price_cents, True
    return raw, False


def _prepare_offer(strategy: Strategy, world: World) -> tuple[str, list[Offer], list[str]]:
    if not world.items:
        return "inventory empty; no offer prepared and no buyer contacted", [], []
    multiplier = strategy.parameters["price_multiplier_bps"]
    offers: list[Offer] = []
    parts: list[str] = []
    for item in world.items:
        quoted, clamped = _quoted_price(item, multiplier)
        note = "not sent and not charged"
        if clamped:
            note += "; quoted price clamped up to the floor"
        if item.quantity_on_hand == 0:
            note += "; quantity on hand is 0 so the offer is not sellable yet"
        offers.append(
            Offer(
                ref=item.sku,
                kind="item",
                quoted_price_cents=quoted,
                currency=item.currency,
                note=note,
            )
        )
        parts.append(
            f"prepared offer {item.sku} {item.name} at {quoted} {item.currency} "
            f"(list {item.list_price_cents}, floor {item.floor_price_cents}, "
            f"multiplier {multiplier} bps, on_hand {item.quantity_on_hand}); {note}"
        )
    return " | ".join(parts), offers, [offer.ref for offer in offers]


def _quote_job(strategy: Strategy, world: World) -> tuple[str, list[Offer], list[str]]:
    if not world.clients:
        return "no consented clients seeded; no quote prepared and no one contacted", [], []
    open_jobs = world.open_jobs
    if not open_jobs:
        return "no open job in the client book; no quote prepared and no one contacted", [], []
    hours = strategy.parameters.get("quote_lead_hours", 24)
    offers: list[Offer] = []
    parts: list[str] = []
    for client, job in open_jobs:
        if job.budget_cents is None:
            price_text = "with no budget seeded"
            quoted = None
        else:
            price_text = f"at budget {job.budget_cents} cents"
            quoted = job.budget_cents
        note = f"draft only; not sent; answer-within {hours} hours"
        offers.append(
            Offer(
                ref=job.job_id,
                kind="job",
                quoted_price_cents=quoted,
                currency=None,
                note=note,
            )
        )
        parts.append(
            f"draft quote for {client.client_id} job {job.job_id} {price_text}; {note}"
        )
    return " | ".join(parts), offers, [offer.ref for offer in offers]


def _wait_inbound(world: World) -> tuple[str, list[Offer], list[str]]:
    if not world.clients:
        return "no clients seeded; waiting for an inbound request; no one contacted", [], []
    count = len(world.clients)
    return (
        f"{count} seeded clients on file; waiting for an inbound request; no one contacted",
        [],
        [],
    )


def _audit_costs(population: list[Strategy]) -> tuple[str, list[Offer], list[str]]:
    rows = sorted(population, key=lambda strategy: (strategy.strategy_id, strategy.version))
    body = ", ".join(
        f"{strategy.strategy_id} v{strategy.version}={strategy.parameters['cost_cents']}c"
        for strategy in rows
    )
    return f"audited active strategy costs: {body}", [], []


def _check_floors(world: World, population: list[Strategy]) -> tuple[str, list[Offer], list[str]]:
    if not world.items:
        return "no inventory seeded; price floors not checked", [], []
    sellers = [
        strategy
        for strategy in population
        if strategy.attempt == "prepare_offer" and "price_multiplier_bps" in strategy.parameters
    ]
    sellers.sort(key=lambda strategy: (strategy.strategy_id, strategy.version))
    parts: list[str] = []
    for item in world.items:
        for strategy in sellers:
            quoted, clamped = _quoted_price(item, strategy.parameters["price_multiplier_bps"])
            mark = "clamped" if clamped else "ok"
            parts.append(
                f"checked {item.sku} against {strategy.strategy_id} v{strategy.version}: "
                f"quoted {quoted} floor {item.floor_price_cents} {mark}"
            )
    if not parts:
        return (
            "no prepare_offer strategy to check against the seeded inventory",
            [],
            [item.sku for item in world.items],
        )
    return " | ".join(parts), [], [item.sku for item in world.items]
