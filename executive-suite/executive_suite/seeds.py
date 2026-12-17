"""Inventory and client seed files.

Both files ship empty. The loader rejects a book that is not explicit about
price floors, fulfillment, and consent. Nothing in here contacts a client
or creates a catalog entry on its own.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_INVENTORY = PACKAGE_ROOT / "seeds" / "inventory.json"
DEFAULT_CLIENTS = PACKAGE_ROOT / "seeds" / "clients.json"

FULFILLMENT = frozenset({"ship", "local_pickup", "digital"})
CONSENT = frozenset({"inbound_only", "named_job"})
JOB_STATUS = frozenset({"open", "closed"})


class SeedError(ValueError):
    pass


@dataclass
class Item:
    sku: str
    name: str
    currency: str
    list_price_cents: int
    floor_price_cents: int
    quantity_on_hand: int
    fulfillment: str


@dataclass
class Job:
    job_id: str
    description: str
    budget_cents: int | None
    status: str


@dataclass
class Client:
    client_id: str
    name: str
    contact_consent: str
    jobs: list[Job]


@dataclass
class World:
    items: list[Item]
    clients: list[Client]

    @property
    def open_jobs(self) -> list[tuple[Client, Job]]:
        pairs: list[tuple[Client, Job]] = []
        for client in self.clients:
            for job in client.jobs:
                if job.status == "open":
                    pairs.append((client, job))
        return pairs


def empty_world() -> World:
    return World(items=[], clients=[])


def load_world(inventory_path: Path | None = None, clients_path: Path | None = None) -> World:
    inventory_path = inventory_path or DEFAULT_INVENTORY
    clients_path = clients_path or DEFAULT_CLIENTS
    items = _load_items(inventory_path)
    clients = _load_clients(clients_path)
    return World(items=items, clients=clients)


def _load_json(path: Path) -> dict:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise SeedError(f"seed file not found: {path}") from exc
    except json.JSONDecodeError as exc:
        raise SeedError(f"{path} is not valid JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise SeedError(f"{path} must be a JSON object")
    return data


def _require_exact_keys(data: dict, keys: set[str], path: Path) -> None:
    if set(data) != keys:
        raise SeedError(f"{path} must contain only {sorted(keys)}")


def _nonempty_str(value: object, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise SeedError(f"{label} must be a non-empty string")
    return value


def _nonneg_int(value: object, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise SeedError(f"{label} must be an integer >= 0")
    return value


def _load_items(path: Path) -> list[Item]:
    data = _load_json(path)
    _require_exact_keys(data, {"items"}, path)
    raw_items = data["items"]
    if not isinstance(raw_items, list):
        raise SeedError(f"{path} field 'items' must be a list")
    items: list[Item] = []
    seen: set[str] = set()
    for index, raw in enumerate(raw_items):
        if not isinstance(raw, dict):
            raise SeedError(f"{path} item {index} must be an object")
        _require_exact_keys(
            raw,
            {
                "sku",
                "name",
                "currency",
                "list_price_cents",
                "floor_price_cents",
                "quantity_on_hand",
                "fulfillment",
            },
            path,
        )
        sku = _nonempty_str(raw["sku"], f"{path} item {index} sku")
        if sku in seen:
            raise SeedError(f"{path} duplicate sku {sku}")
        seen.add(sku)
        currency = _nonempty_str(raw["currency"], f"{path} item {index} currency")
        if len(currency) != 3 or not currency.isalpha() or currency != currency.upper():
            raise SeedError(f"{path} item {sku} currency must be three uppercase letters")
        list_price = _nonneg_int(raw["list_price_cents"], f"{path} item {sku} list_price_cents")
        floor = _nonneg_int(raw["floor_price_cents"], f"{path} item {sku} floor_price_cents")
        if floor > list_price:
            raise SeedError(f"{path} item {sku} floor_price_cents is above list_price_cents")
        quantity = _nonneg_int(raw["quantity_on_hand"], f"{path} item {sku} quantity_on_hand")
        fulfillment = raw["fulfillment"]
        if fulfillment not in FULFILLMENT:
            raise SeedError(f"{path} item {sku} fulfillment must be one of {sorted(FULFILLMENT)}")
        items.append(
            Item(
                sku=sku,
                name=_nonempty_str(raw["name"], f"{path} item {sku} name"),
                currency=currency,
                list_price_cents=list_price,
                floor_price_cents=floor,
                quantity_on_hand=quantity,
                fulfillment=fulfillment,
            )
        )
    items.sort(key=lambda item: item.sku)
    return items


def _load_clients(path: Path) -> list[Client]:
    data = _load_json(path)
    _require_exact_keys(data, {"clients"}, path)
    raw_clients = data["clients"]
    if not isinstance(raw_clients, list):
        raise SeedError(f"{path} field 'clients' must be a list")
    clients: list[Client] = []
    seen: set[str] = set()
    for index, raw in enumerate(raw_clients):
        if not isinstance(raw, dict):
            raise SeedError(f"{path} client {index} must be an object")
        _require_exact_keys(raw, {"client_id", "name", "contact_consent", "jobs"}, path)
        client_id = _nonempty_str(raw["client_id"], f"{path} client {index} client_id")
        if client_id in seen:
            raise SeedError(f"{path} duplicate client_id {client_id}")
        seen.add(client_id)
        consent = raw["contact_consent"]
        if consent not in CONSENT:
            raise SeedError(
                f"{path} client {client_id} contact_consent must be one of {sorted(CONSENT)}. "
                "The suite does not cold-contact anyone."
            )
        jobs = _load_jobs(raw["jobs"], path, client_id)
        clients.append(
            Client(
                client_id=client_id,
                name=_nonempty_str(raw["name"], f"{path} client {client_id} name"),
                contact_consent=consent,
                jobs=jobs,
            )
        )
    clients.sort(key=lambda client: client.client_id)
    return clients


def _load_jobs(raw_jobs: object, path: Path, client_id: str) -> list[Job]:
    if not isinstance(raw_jobs, list):
        raise SeedError(f"{path} client {client_id} jobs must be a list")
    jobs: list[Job] = []
    seen: set[str] = set()
    for index, raw in enumerate(raw_jobs):
        if not isinstance(raw, dict):
            raise SeedError(f"{path} client {client_id} job {index} must be an object")
        _require_exact_keys(raw, {"job_id", "description", "budget_cents", "status"}, path)
        job_id = _nonempty_str(raw["job_id"], f"{path} client {client_id} job {index} job_id")
        if job_id in seen:
            raise SeedError(f"{path} client {client_id} duplicate job_id {job_id}")
        seen.add(job_id)
        budget = raw["budget_cents"]
        if budget is not None:
            budget = _nonneg_int(budget, f"{path} client {client_id} job {job_id} budget_cents")
        status = raw["status"]
        if status not in JOB_STATUS:
            raise SeedError(f"{path} client {client_id} job {job_id} status must be open or closed")
        jobs.append(
            Job(
                job_id=job_id,
                description=_nonempty_str(raw["description"], f"{path} job {job_id} description"),
                budget_cents=budget,
                status=status,
            )
        )
    jobs.sort(key=lambda job: job.job_id)
    return jobs
