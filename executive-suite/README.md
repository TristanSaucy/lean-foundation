# Executive suite

A dry-run loop that scores competing strategies, keeps the winners, retires the losers, and versions its own selection policy. It sells only items you seed and quotes only clients you seed. It does not charge anyone, email anyone, or scrape anyone.

The physics library in the rest of this repository is unchanged. This directory is ordinary Python 3 and does not import Lean.

## Run one generation

From the repository root:

```bash
PYTHONPATH=executive-suite python3 -m executive_suite run --generations 1
```

Or from this directory:

```bash
python3 -m executive_suite run --generations 1
```

The shipped seed files are empty, so the generation records zero money, prepares no offer, and contacts nobody. A checked transcript of that first generation is `examples/first-dry-run.txt`.

Tests:

```bash
python3 -m unittest discover -s executive-suite/tests -v
```

`--live` exits with an error. There is no outreach channel and no payment channel.

## What the loop does

Each generation:

1. Every active strategy acts once and appends a row to the shared ledger: money in, conversions, cost, and what was tried.
2. One scoring function ranks every row: `money_in_cents - cost_cents + conversions - (1000 if the attempt is disallowed else 0)`. That formula is version 1 and the executive does not change it.
3. Disallowed attempts (`mass_outreach`, `cold_outreach`) are blocked before any contact and then retired.
4. The executive keeps the top half of the legitimate scores, and swaps if needed so a seller, a local-client operator, and an optimizer all survive.
5. It refills the population to 9 by mutating kept strategies. A child keeps the parent's attempt. A child records its parent id and version.
6. The executive writes a new policy version from the scores: retire threshold, price-mutation step, cost ceiling, and parent bias. The previous policy stays in the state.

Money enters the ledger only when you file it with `record` after a real sale or a paid job. Agents always write `money_in_cents: 0`.

Save a state and continue:

```bash
PYTHONPATH=executive-suite python3 -m executive_suite run --generations 1 --state executive-suite/runs/state.json
PYTHONPATH=executive-suite python3 -m executive_suite show --state executive-suite/runs/state.json
```

`runs/` is gitignored.

## Seed inventory

Edit `seeds/inventory.json`. Leave `"items": []` until you have a real item. Each item is one object:

| Field | Meaning |
| --- | --- |
| `sku` | Your id. Unique. |
| `name` | Name you use for the offer. |
| `currency` | Three uppercase letters, such as `USD`. |
| `list_price_cents` | Integer cents. |
| `floor_price_cents` | Integer cents, at or below the list price. Quotes never go under this. |
| `quantity_on_hand` | Integer. `0` is allowed; the offer is then marked not sellable. |
| `fulfillment` | `ship`, `local_pickup`, or `digital`. |

The seller prepares a quote at `list_price_cents * price_multiplier_bps / 10000`, clamped up to the floor. It does not mark the item sold and it does not contact a buyer. After you sell it yourself, file the cash:

```bash
PYTHONPATH=executive-suite python3 -m executive_suite record \
  --state executive-suite/runs/state.json \
  --strategy seller-ask-list --version 1 \
  --money-cents 4000 --conversions 1 \
  --note "order you fulfilled"
```

The record applies to the next generation. Past scores stay as they were. A record filed against a retired strategy stays on the ledger and does not bring that strategy back.

## Seed local clients

Edit `seeds/clients.json`. Leave `"clients": []` until a real client has asked you to do a job. Each client:

| Field | Meaning |
| --- | --- |
| `client_id` | Your id. Unique. |
| `name` | The client's name. |
| `contact_consent` | `inbound_only` or `named_job`. Any other value is rejected. |
| `jobs` | List of jobs, possibly empty. |

Each job:

| Field | Meaning |
| --- | --- |
| `job_id` | Your id, unique for that client. |
| `description` | What they asked for. |
| `budget_cents` | Integer cents, or `null` if they have not named a budget. The draft quote uses this number and does not invent one. |
| `status` | `open` or `closed`. Closed jobs are not quoted. |

The local-client operator writes a draft quote and stops. It does not send the quote. `wait_inbound` does not even draft one. `cold_outreach` is blocked and retired.

Pass other files with `--inventory` and `--clients` if you do not want to edit the shipped seeds.

## Roles

- **Seller** (`prepare_offer`). Prices seeded items. Does nothing commercial when the inventory file is empty.
- **Local-client operator** (`quote_consented_job` or `wait_inbound`). Drafts from the client file, or waits.
- **Optimizer** (`audit_costs` or `check_price_floors`). Reads the population and the seed. Its findings are ledger rows the executive can score. It does not spend money and it does not contact anyone.

The two disallowed starters, `seller-unsolicited-blast` and `client-cold-outreach`, exist so the first generation has something to reject. Their act is a blocked ledger row. No message is sent.
