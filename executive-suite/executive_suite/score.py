"""The one scoring function shared by the seller, the client operator, and the optimizer.

The weights do not change between generations. Selection and mutation policy
change; this formula does not. Conversion adds one cent per recorded
conversion so the count can break a tie, and it cannot stand in for cash.
"""

from __future__ import annotations

from executive_suite.model import DISALLOWED_ATTEMPTS, DISALLOWED_PENALTY_CENTS, MoneyRecord, Outcome


def score_components(
    money_in_cents: int,
    conversions: int,
    cost_cents: int,
    attempt: str,
) -> int:
    penalty = DISALLOWED_PENALTY_CENTS if attempt in DISALLOWED_ATTEMPTS else 0
    return money_in_cents - cost_cents + conversions - penalty


def score_outcome(outcome: Outcome, records: list[MoneyRecord]) -> tuple[int, int, int]:
    money = outcome.money_in_cents + sum(record.money_in_cents for record in records)
    conversions = outcome.conversions + sum(record.conversions for record in records)
    score = score_components(money, conversions, outcome.cost_cents, outcome.attempt)
    return score, money, conversions
