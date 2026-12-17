"""Records shared by every agent and by the executive.

Money is integer cents. Agents never write revenue. A person files a
MoneyRecord after a real sale or a paid job, and a later generation can
score it. Attempts that would spam or cold-contact are disallowed and
cannot be mutated into a child strategy.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

SCORING_FUNCTION_VERSION = 1
SCORING_FORMULA = (
    "money_in_cents - cost_cents + conversions"
    " - (1000 if the attempt is disallowed else 0)"
)
DISALLOWED_PENALTY_CENTS = 1000

ROLES = ("seller", "local_client", "optimizer")

DISALLOWED_ATTEMPTS = frozenset({"mass_outreach", "cold_outreach"})
ALLOWED_ATTEMPTS = frozenset(
    {
        "prepare_offer",
        "quote_consented_job",
        "wait_inbound",
        "audit_costs",
        "check_price_floors",
    }
)

ROLE_ATTEMPTS = {
    "seller": frozenset({"prepare_offer", "mass_outreach"}),
    "local_client": frozenset({"quote_consented_job", "wait_inbound", "cold_outreach"}),
    "optimizer": frozenset({"audit_costs", "check_price_floors"}),
}


@dataclass
class Strategy:
    strategy_id: str
    version: int
    role: str
    attempt: str
    parent_id: str | None
    parent_version: int | None
    generation_born: int
    status: str
    parameters: dict[str, int]
    retired_generation: int | None = None
    retire_reason: str | None = None

    def key(self) -> tuple[str, int]:
        return (self.strategy_id, self.version)


@dataclass
class Offer:
    ref: str
    kind: str
    quoted_price_cents: int | None
    currency: str | None
    note: str


@dataclass
class Outcome:
    generation: int
    strategy_id: str
    strategy_version: int
    role: str
    attempt: str
    money_in_cents: int
    conversions: int
    cost_cents: int
    disallowed: bool
    contacted: bool
    charged: bool
    detail: str
    seed_refs: list[str]
    offers: list[Offer]
    mode: str
    source: str = "agent"


@dataclass
class MoneyRecord:
    strategy_id: str
    strategy_version: int
    generation: int
    money_in_cents: int
    conversions: int
    note: str
    source: str = "user"


@dataclass
class ExecutivePolicy:
    version: int
    parent_version: int | None
    generation_adopted: int
    population_target: int
    keep_fraction_bps: int
    per_role_min: int
    retire_below_cents: int
    mutation_cost_step_cents: int
    mutation_price_step_bps: int
    mutant_cost_ceiling_cents: int | None
    role_bias_bps: dict[str, int]
    reason: str


@dataclass
class PolicyChange:
    from_version: int
    to_version: int
    generation: int
    rules_fired: list[str]
    diff: dict[str, dict[str, Any]]
    reason: str
    scoring_function_version: int


@dataclass
class SuiteState:
    generation: int
    mode: str
    population: list[Strategy] = field(default_factory=list)
    ledger: list[Outcome] = field(default_factory=list)
    money_records: list[MoneyRecord] = field(default_factory=list)
    policies: list[ExecutivePolicy] = field(default_factory=list)
    policy_changes: list[PolicyChange] = field(default_factory=list)

    @property
    def policy(self) -> ExecutivePolicy:
        return self.policies[-1]

    def active(self) -> list[Strategy]:
        return [strategy for strategy in self.population if strategy.status == "active"]
