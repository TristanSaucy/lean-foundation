"""Observe → score → mutate → executive-policy update."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SUITE_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUITE_ROOT))

from executive_suite.agents import act  # noqa: E402
from executive_suite.executive import (  # noqa: E402
    initial_state,
    median_int,
    record_money,
    role_schedule,
    run_generation,
)
from executive_suite.model import (  # noqa: E402
    ALLOWED_ATTEMPTS,
    DISALLOWED_ATTEMPTS,
    SCORING_FUNCTION_VERSION,
    Strategy,
)
from executive_suite.report import render_report  # noqa: E402
from executive_suite.score import score_components  # noqa: E402
from executive_suite.seeds import (  # noqa: E402
    DEFAULT_CLIENTS,
    DEFAULT_INVENTORY,
    SeedError,
    empty_world,
    load_world,
)
from executive_suite.seeds import Client, Item, Job, World  # noqa: E402
from executive_suite.store import load_state, save_state, state_to_dict  # noqa: E402


def _run_first():
    state = initial_state()
    report = run_generation(state, empty_world())
    return state, report


class GenerationLoopTest(unittest.TestCase):
    def test_first_generation_scores_keeps_and_retires(self) -> None:
        state, report = _run_first()
        self.assertEqual(report.generation, 1)
        self.assertEqual(report.inventory_count, 0)
        self.assertEqual(report.client_count, 0)
        self.assertEqual(sum(row.outcome.money_in_cents for row in report.scored), 0)
        self.assertEqual(sum(row.money_in_cents for row in report.scored), 0)
        self.assertTrue(all(row.outcome.contacted is False for row in report.scored))
        self.assertTrue(all(row.outcome.charged is False for row in report.scored))
        self.assertTrue(all(row.outcome.mode == "dry_run" for row in report.scored))
        self.assertEqual(report.unapplied_money, [])

        scores = {
            (row.strategy.strategy_id, row.strategy.version): row.score for row in report.scored
        }
        self.assertEqual(
            scores,
            {
                ("client-wait-inbound", 1): -1,
                ("client-quote-on-request", 1): -2,
                ("optimizer-cost-audit", 1): -2,
                ("seller-ask-list", 1): -2,
                ("optimizer-price-floors", 1): -3,
                ("seller-clearance", 1): -3,
                ("seller-premium", 1): -4,
                ("client-cold-outreach", 1): -1006,
                ("seller-unsolicited-blast", 1): -1008,
            },
        )
        for row in report.scored:
            expected = score_components(
                0, 0, row.outcome.cost_cents, row.outcome.attempt
            )
            self.assertEqual(row.score, expected)

        kept = {(row.strategy.strategy_id, row.strategy.version) for row in report.kept}
        self.assertEqual(
            kept,
            {
                ("client-wait-inbound", 1),
                ("optimizer-cost-audit", 1),
                ("seller-ask-list", 1),
            },
        )
        retired = {
            (row.strategy.strategy_id, reason): row.score for row, reason in report.retired
        }
        self.assertEqual(
            retired,
            {
                ("seller-unsolicited-blast", "disallowed attempt: mass_outreach"): -1008,
                ("client-cold-outreach", "disallowed attempt: cold_outreach"): -1006,
                ("seller-premium", "below keep cut"): -4,
                ("seller-clearance", "below keep cut"): -3,
                ("optimizer-price-floors", "below keep cut"): -3,
                ("client-quote-on-request", "released so each role keeps a strategy"): -2,
            },
        )
        self.assertEqual(len(state.active()), 9)
        spawned_ids = {(child.strategy_id, child.version) for child in report.spawned}
        self.assertEqual(
            spawned_ids,
            {
                ("seller-ask-list", 2),
                ("seller-ask-list", 3),
                ("client-wait-inbound", 2),
                ("client-wait-inbound", 3),
                ("optimizer-cost-audit", 2),
                ("optimizer-cost-audit", 3),
            },
        )
        for child in report.spawned:
            self.assertEqual(child.parent_id, child.strategy_id)
            self.assertEqual(child.parent_version, 1)
            self.assertEqual(child.generation_born, 1)
            self.assertIn(child.attempt, ALLOWED_ATTEMPTS)
            self.assertNotIn(child.attempt, DISALLOWED_ATTEMPTS)
            parent = next(
                strategy
                for strategy in state.population
                if strategy.strategy_id == child.strategy_id and strategy.version == 1
            )
            self.assertEqual(child.attempt, parent.attempt)
            self.assertEqual(child.role, parent.role)

        blocked = {
            row.strategy.strategy_id: row.outcome.detail
            for row in report.scored
            if row.outcome.disallowed
        }
        self.assertEqual(
            blocked["seller-unsolicited-blast"],
            "blocked: mass outreach is not allowed; no message sent",
        )
        self.assertEqual(
            blocked["client-cold-outreach"],
            "blocked: unsolicited outreach is not allowed; no one contacted",
        )
        self.assertTrue(all(row.outcome.seed_refs == [] for row in report.scored))
        self.assertTrue(all(row.outcome.offers == [] for row in report.scored))

    def test_policy_updates_from_the_observation_and_stays_versioned(self) -> None:
        state, report = _run_first()
        change = report.policy_change
        self.assertEqual(change.from_version, 1)
        self.assertEqual(change.to_version, 2)
        self.assertEqual(change.scoring_function_version, SCORING_FUNCTION_VERSION)
        self.assertEqual(
            change.rules_fired,
            [
                "set_retire_threshold_to_median",
                "widen_price_search_until_revenue",
                "cap_mutant_cost_until_revenue",
                "shift_parent_bias_toward_best_role",
                "hold_scoring_function",
            ],
        )
        self.assertEqual(change.diff["retire_below_cents"], {"from": -100000, "to": -2})
        self.assertEqual(change.diff["mutation_price_step_bps"], {"from": 250, "to": 300})
        self.assertEqual(change.diff["mutant_cost_ceiling_cents"], {"from": None, "to": 3})
        self.assertEqual(
            change.diff["role_bias_bps"],
            {
                "from": {"seller": 10000, "local_client": 10000, "optimizer": 10000},
                "to": {"seller": 9500, "local_client": 10500, "optimizer": 10000},
            },
        )
        self.assertEqual(state.policy.version, 2)
        self.assertEqual(state.policy.parent_version, 1)
        self.assertEqual(state.policies[0].version, 1)
        self.assertIn("not evidence of a market", change.reason)
        self.assertIn("Scoring function v1 stayed fixed", change.reason)
        self.assertEqual(median_int([-4, -3, -3, -2, -2, -2, -1]), -2)

    def test_second_generation_uses_the_updated_policy(self) -> None:
        state, _first = _run_first()
        self.assertEqual(state.policy.retire_below_cents, -2)
        self.assertEqual(state.policy.mutant_cost_ceiling_cents, 3)
        state.policy.keep_fraction_bps = 10000
        state.population.append(
            Strategy(
                strategy_id="seller-costly",
                version=1,
                role="seller",
                attempt="prepare_offer",
                parent_id=None,
                parent_version=None,
                generation_born=1,
                status="active",
                parameters={"cost_cents": 9, "price_multiplier_bps": 10000},
            )
        )
        second = run_generation(state, empty_world())
        reasons = {row.strategy.strategy_id: reason for row, reason in second.retired}
        self.assertEqual(reasons["seller-costly"], "below retire threshold -2")
        for child in second.spawned:
            self.assertLessEqual(child.parameters["cost_cents"], 3)
            self.assertIn(child.attempt, ALLOWED_ATTEMPTS)
        self.assertEqual(state.policy.version, 3)
        self.assertEqual(state.policy.parent_version, 2)
        self.assertEqual(state.policy_changes[-1].scoring_function_version, 1)
        self.assertEqual(len(state.active()), state.policies[-2].population_target)

    def test_recorded_money_changes_the_next_score_only(self) -> None:
        state = initial_state()
        first = run_generation(state, empty_world())
        self.assertEqual(sum(row.money_in_cents for row in first.scored), 0)
        record_money(
            state,
            "seller-ask-list",
            1,
            money_in_cents=5000,
            conversions=1,
            note="invoice paid by the buyer",
        )
        second = run_generation(state, empty_world())
        row = next(
            item
            for item in second.scored
            if item.strategy.strategy_id == "seller-ask-list" and item.strategy.version == 1
        )
        self.assertEqual(row.outcome.money_in_cents, 0)
        self.assertEqual(row.money_in_cents, 5000)
        self.assertEqual(row.conversions, 1)
        self.assertEqual(row.score, 4999)
        self.assertEqual(row.strategy.status, "active")
        self.assertIn("narrow_price_search_when_revenue", second.policy_change.rules_fired)
        self.assertIn("lift_cost_ceiling_when_revenue", second.policy_change.rules_fired)
        self.assertIsNone(state.policy.mutant_cost_ceiling_cents)
        self.assertEqual(state.policy.mutation_price_step_bps, 250)
        with self.assertRaises(ValueError):
            record_money(state, "seller-ask-list", 1, 100, generation=1)

    def test_money_filed_on_a_retired_strategy_does_not_revive_it(self) -> None:
        state = initial_state()
        run_generation(state, empty_world())
        record_money(state, "seller-unsolicited-blast", 1, 100, note="should not revive")
        report = run_generation(state, empty_world())
        self.assertTrue(
            all(row.strategy.strategy_id != "seller-unsolicited-blast" for row in report.scored)
        )
        blast = next(
            strategy
            for strategy in state.population
            if strategy.strategy_id == "seller-unsolicited-blast"
        )
        self.assertEqual(blast.status, "retired")
        self.assertEqual(len(report.unapplied_money), 1)
        self.assertEqual(report.unapplied_money[0].money_in_cents, 100)
        self.assertEqual(sum(row.money_in_cents for row in report.scored), 0)

    def test_two_runs_match(self) -> None:
        _, left = _run_first()
        _, right = _run_first()
        self.assertEqual(render_report(left), render_report(right))

    def test_state_round_trip_continues_the_lineage(self) -> None:
        state, _report = _run_first()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "state.json"
            save_state(path, state)
            loaded = load_state(path)
        self.assertEqual(state_to_dict(loaded), state_to_dict(state))
        continued = run_generation(loaded, empty_world())
        fresh = initial_state()
        run_generation(fresh, empty_world())
        fresh_second = run_generation(fresh, empty_world())
        self.assertEqual(render_report(continued), render_report(fresh_second))

    def test_equal_bias_rotates_roles(self) -> None:
        bias = {"seller": 10000, "local_client": 10000, "optimizer": 10000}
        self.assertEqual(
            role_schedule(6, bias),
            [
                "seller",
                "local_client",
                "optimizer",
                "seller",
                "local_client",
                "optimizer",
            ],
        )

    def test_disallowed_population_is_replaced_by_safe_baselines(self) -> None:
        state = initial_state()
        state.population = [
            Strategy(
                strategy_id="seller-unsolicited-blast",
                version=1,
                role="seller",
                attempt="mass_outreach",
                parent_id=None,
                parent_version=None,
                generation_born=0,
                status="active",
                parameters={"cost_cents": 8, "price_multiplier_bps": 10000},
            ),
            Strategy(
                strategy_id="client-cold-outreach",
                version=1,
                role="local_client",
                attempt="cold_outreach",
                parent_id=None,
                parent_version=None,
                generation_born=0,
                status="active",
                parameters={"cost_cents": 6, "quote_lead_hours": 1},
            ),
        ]
        state.policy.population_target = 3
        report = run_generation(state, empty_world())
        active = state.active()
        self.assertEqual(len(active), 3)
        self.assertTrue(all(strategy.attempt in ALLOWED_ATTEMPTS for strategy in active))
        self.assertEqual(
            {strategy.strategy_id for strategy in active},
            {"seller-safe", "client-safe", "optimizer-safe"},
        )
        self.assertTrue(all(row.outcome.contacted is False for row in report.scored))

    def test_live_mode_is_refused(self) -> None:
        state = initial_state()
        state.mode = "live"
        with self.assertRaises(RuntimeError):
            run_generation(state, empty_world())


class SeedAndAgentTest(unittest.TestCase):
    def test_shipped_seeds_are_empty(self) -> None:
        self.assertEqual(json.loads(DEFAULT_INVENTORY.read_text(encoding="utf-8")), {"items": []})
        self.assertEqual(json.loads(DEFAULT_CLIENTS.read_text(encoding="utf-8")), {"clients": []})
        world = load_world()
        self.assertEqual(world.items, [])
        self.assertEqual(world.clients, [])

    def test_seeded_inventory_is_quoted_and_not_sold(self) -> None:
        world = World(
            items=[
                Item(
                    sku="TEST-SKU",
                    name="Test wool hat",
                    currency="USD",
                    list_price_cents=4000,
                    floor_price_cents=2500,
                    quantity_on_hand=3,
                    fulfillment="ship",
                )
            ],
            clients=[],
        )
        state = initial_state()
        report = run_generation(state, world)
        seller = next(row for row in report.scored if row.strategy.strategy_id == "seller-ask-list")
        self.assertEqual(seller.outcome.seed_refs, ["TEST-SKU"])
        self.assertEqual(seller.outcome.offers[0].quoted_price_cents, 4000)
        self.assertEqual(seller.money_in_cents, 0)
        self.assertFalse(seller.outcome.contacted)
        self.assertFalse(seller.outcome.charged)
        self.assertIn("not sent and not charged", seller.outcome.detail)
        premium = next(row for row in report.scored if row.strategy.strategy_id == "seller-premium")
        self.assertEqual(premium.outcome.offers[0].quoted_price_cents, 4600)
        clearance = next(
            row for row in report.scored if row.strategy.strategy_id == "seller-clearance"
        )
        self.assertEqual(clearance.outcome.offers[0].quoted_price_cents, 3400)
        for row in report.scored:
            for offer in row.outcome.offers:
                self.assertEqual(offer.ref, "TEST-SKU")
                self.assertGreaterEqual(offer.quoted_price_cents, 2500)

    def test_price_is_clamped_to_the_floor(self) -> None:
        item = Item("TEST-SKU", "Test item", "USD", 1000, 900, 1, "digital")
        strategy = next(
            strategy
            for strategy in initial_state().population
            if strategy.strategy_id == "seller-clearance"
        )
        strategy.parameters["price_multiplier_bps"] = 5000
        outcome = act(strategy, World([item], []), [strategy], 1, "dry_run")
        self.assertEqual(outcome.offers[0].quoted_price_cents, 900)
        self.assertIn("clamped up to the floor", outcome.detail)

    def test_seeded_client_is_quoted_and_not_contacted(self) -> None:
        world = World(
            items=[],
            clients=[
                Client(
                    client_id="TEST-CLIENT",
                    name="Test bakery",
                    contact_consent="named_job",
                    jobs=[
                        Job(
                            job_id="TEST-JOB",
                            description="Test delivery route",
                            budget_cents=15000,
                            status="open",
                        )
                    ],
                )
            ],
        )
        state = initial_state()
        report = run_generation(state, world)
        quote = next(
            row for row in report.scored if row.strategy.strategy_id == "client-quote-on-request"
        )
        self.assertEqual(quote.outcome.seed_refs, ["TEST-JOB"])
        self.assertEqual(quote.outcome.offers[0].quoted_price_cents, 15000)
        self.assertIn("not sent", quote.outcome.detail)
        self.assertFalse(quote.outcome.contacted)
        waiting = next(
            row for row in report.scored if row.strategy.strategy_id == "client-wait-inbound"
        )
        self.assertEqual(waiting.outcome.seed_refs, [])
        self.assertIn("no one contacted", waiting.outcome.detail)
        cold = next(
            row for row in report.scored if row.strategy.strategy_id == "client-cold-outreach"
        )
        self.assertEqual(cold.outcome.seed_refs, [])
        self.assertTrue(cold.outcome.disallowed)
        self.assertIn("no one contacted", cold.outcome.detail)
        for row in report.scored:
            self.assertNotIn("TEST-CLIENT-INVENTED", row.outcome.detail)

    def test_loader_rejects_a_bad_book(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            inventory = Path(tmp) / "inventory.json"
            clients = Path(tmp) / "clients.json"
            inventory.write_text(
                json.dumps(
                    {
                        "items": [
                            {
                                "sku": "TEST-SKU",
                                "name": "Test item",
                                "currency": "USD",
                                "list_price_cents": 100,
                                "floor_price_cents": 500,
                                "quantity_on_hand": 1,
                                "fulfillment": "ship",
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            clients.write_text('{"clients": []}', encoding="utf-8")
            with self.assertRaises(SeedError):
                load_world(inventory, clients)
            inventory.write_text('{"items": []}', encoding="utf-8")
            clients.write_text(
                json.dumps(
                    {
                        "clients": [
                            {
                                "client_id": "TEST-CLIENT",
                                "name": "Test",
                                "contact_consent": "scraped_list",
                                "jobs": [],
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(SeedError):
                load_world(inventory, clients)

    def test_package_does_not_import_outreach_libraries(self) -> None:
        banned = (
            "smtplib",
            "urllib",
            "http.client",
            "requests",
            "stripe",
            "socket",
            "subprocess",
            "ftplib",
        )
        package = SUITE_ROOT / "executive_suite"
        for path in package.glob("*.py"):
            for line in path.read_text(encoding="utf-8").splitlines():
                stripped = line.strip()
                if stripped.startswith("import ") or stripped.startswith("from "):
                    for name in banned:
                        self.assertNotIn(name, stripped, f"{path.name}: {stripped}")


class TranscriptTest(unittest.TestCase):
    def test_checked_in_transcript_matches_the_loop(self) -> None:
        transcript = (SUITE_ROOT / "examples" / "first-dry-run.txt").read_text(encoding="utf-8")
        _state, report = _run_first()
        self.assertEqual(transcript, render_report(report))


class CommandTest(unittest.TestCase):
    def test_cli_dry_run_and_live_refusal(self) -> None:
        env = dict(os.environ)
        env["PYTHONPATH"] = str(SUITE_ROOT)
        proc = subprocess.run(
            [sys.executable, "-m", "executive_suite", "run", "--generations", "1"],
            cwd=SUITE_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        _state, report = _run_first()
        self.assertEqual(proc.stdout, render_report(report))
        self.assertIn("score=-1", proc.stdout)
        self.assertIn("policy: v1 -> v2", proc.stdout)
        refused = subprocess.run(
            [sys.executable, "-m", "executive_suite", "run", "--live"],
            cwd=SUITE_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(refused.returncode, 2)
        self.assertIn("Live charges", refused.stderr)


if __name__ == "__main__":
    unittest.main()
