"""Dry-run executive suite for legitimate selling and client work.

The loop observes strategy outcomes, scores them with one shared function,
retires losers, mutates winners, and versions its own selection policy.
It does not charge anyone, contact anyone, or invent inventory or clients.
"""

from executive_suite.executive import initial_state, record_money, run_generation
from executive_suite.model import SCORING_FORMULA, SCORING_FUNCTION_VERSION
from executive_suite.seeds import load_world

__all__ = [
    "SCORING_FORMULA",
    "SCORING_FUNCTION_VERSION",
    "initial_state",
    "load_world",
    "record_money",
    "run_generation",
]
