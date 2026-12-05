"""Deterministic pytest -W error suite for ARR-2026-3M1EEG1T689ADSMW (v2)."""
from __future__ import annotations

import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "src" / "python"))

import ast_zero_float_audit
import verify_commutator_cost_v2 as v2


def test_zero_float_ast_audit() -> None:
    target = REPO_ROOT / "src" / "python" / "verify_commutator_cost_v2.py"
    assert ast_zero_float_audit.audit_file(target) == []


def test_horn_triples_d4_and_d5_lr_match_recursive() -> None:
    t4_rec = v2.horn_triples_recursive(4)
    t4_lr = v2.horn_triples_lr(4)
    assert t4_rec == t4_lr
    assert [len(t4_lr[r]) for r in (1, 2, 3)] == [10, 21, 10]

    t5_rec = v2.horn_triples_recursive(5)
    t5_lr = v2.horn_triples_lr(5)
    assert t5_rec == t5_lr
    assert [len(t5_lr[r]) for r in (1, 2, 3, 4)] == [15, 56, 56, 15]


def test_general_d_weighted_shift_and_spikes() -> None:
    res = v2.verify_general_d_weighted_shift_and_spikes(10)
    assert res["all_passed"] is True
    assert len(res["spikes"]) == 9


def test_d4_complete_exact_certificates() -> None:
    t4_lr = v2.horn_triples_lr(4)
    t4_all = [tr for r in (1, 2, 3) for tr in t4_lr[r]]
    res = v2.verify_d4_complete(t4_all)
    assert res["table1_all_lidskii"] is True
    assert all(v["horn_41_all_nonneg"] for v in res["chambers"].values())


def test_d5_lidskii_to_horn_phase_transition() -> None:
    t5_lr = v2.horn_triples_lr(5)
    t5_all = [tr for r in (1, 2, 3, 4) for tr in t5_lr[r]]
    res = v2.verify_d5_phase_transition(t5_all)
    assert res["d5_lidskii_count"] == 56
    assert res["d5_weyl_lidskii_count"] == 68
    assert res["kappa5_lidskii"] == 10
    assert res["kappa5_weyl_lidskii"] == 10
    assert res["kappa5_exact"] == 11
    assert res["strict_gap"] == 1
    assert res["matrix_verified"] is True


def test_saved_summary_consistency() -> None:
    summary_path = REPO_ROOT / "data" / "verification_summary.json"
    assert summary_path.is_file()
    data = json.loads(summary_path.read_text(encoding="utf-8"))
    assert data["zero_float_exact"] is True
    assert data["d4_counts_by_r"]["total"] == 41
    assert data["d5_counts_by_r"]["total"] == 142
