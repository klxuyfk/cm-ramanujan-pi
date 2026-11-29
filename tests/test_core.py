"""Core unit tests for ramanujan_series (subset independent of the exploratory scripts)."""
from fractions import Fraction
import json
import os
import sys

import mpmath as mp

sys.path.append(os.path.dirname(os.path.dirname(__file__)))

from ramanujan_series import _ordered_unique_ab_pairs, build_clean_series, build_series
from ramanujan_series import _series_residual
from ramanujan_series import clean_lambda_power_rewrite
from ramanujan_series import choose_AB
from ramanujan_series import coeff_ab, coeff_balanced_hypergeom, int_base
from ramanujan_series import int_base_params, integer_balanced_coeffs, lambda_algebraic_data
from ramanujan_series import iter_integer_series, main, parse_dps_schedule, parse_fraction
from ramanujan_series import ramanujan_sato_residual, search_ramanujan_sato_series
from ramanujan_series import search_clean_integer_series, search_integer_series

def test_build_series_output():
    series = build_series(D=-7, a=Fraction(1, 2), b=Fraction(1, 2))
    assert series['D'] == -7
    assert series['A'] == -10075
    assert series['B'] == 9937
    assert series['K'] == Fraction(29, 913396)
    assert series['base'] == 16
    assert series['coeffs'] == [1, 4, 36, 400, 4900, 63504]



def test_coeff_ab_exact():
    # small sanity check on exact hypergeometric coefficients
    expected = [
        Fraction(1, 1),
        Fraction(1, 4),
        Fraction(9, 64),
        Fraction(25, 256),
    ]
    for n, exp in enumerate(expected):
        assert coeff_ab(Fraction(1, 2), Fraction(1, 2), n) == exp



def test_balanced_3f2_coefficients_match_classical_ramanujan_terms():
    params = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))

    assert coeff_balanced_hypergeom(params, 1) == Fraction(3, 32)
    assert int_base_params(params, n_max=8) == 256
    assert integer_balanced_coeffs(params, 256, 5) == [
        1,
        24,
        2520,
        369600,
        63063000,
        11732745024,
    ]



def test_search_ramanujan_sato_rediscovers_9801_formula():
    results = search_ramanujan_sato_series(
        root_min=390,
        root_max=400,
        radicands=(2,),
        terms=8,
        dps=100,
        maxcoeff=100000,
        n_show=5,
        validation_terms=12,
    )

    assert len(results) == 1
    formula = results[0]
    assert formula["root"] == 396
    assert formula["term_denominator"] == 396 ** 4
    assert formula["A"] == 26390
    assert formula["B"] == 1103
    assert formula["prefactor"].coefficient == Fraction(2, 9801)
    assert formula["prefactor"].radicand == 2
    assert formula["relation"] == (52780, 2206, -9801)
    assert ramanujan_sato_residual(formula, terms=12, dps=100) < mp.mpf("1e-80")



def test_search_ramanujan_sato_rediscovers_bauer_formula():
    results = search_ramanujan_sato_series(
        params=(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
        root_min=64,
        root_max=64,
        root_power=1,
        denominator_signs=(-1,),
        radicands=(1,),
        terms=8,
        dps=100,
        maxcoeff=1000,
        n_show=5,
        validation_terms=16,
    )

    assert len(results) == 1
    formula = results[0]
    assert formula["term_denominator"] == -64
    assert formula["A"] == 4
    assert formula["B"] == 1
    assert formula["prefactor"].coefficient == Fraction(1, 2)
    assert formula["prefactor"].radicand == 1
    assert formula["relation"] == (4, 1, -2)
    assert ramanujan_sato_residual(formula, terms=16, dps=100) < mp.mpf("1e-80")



def test_search_ramanujan_sato_rediscovers_binomial_256_formula():
    results = search_ramanujan_sato_series(
        params=(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
        root_min=256,
        root_max=256,
        root_power=1,
        denominator_signs=(1,),
        radicands=(1,),
        terms=8,
        dps=100,
        maxcoeff=1000,
        n_show=5,
        validation_terms=16,
    )

    assert len(results) == 1
    formula = results[0]
    assert formula["term_denominator"] == 256
    assert formula["A"] == 6
    assert formula["B"] == 1
    assert formula["prefactor"].coefficient == Fraction(1, 4)
    assert formula["prefactor"].radicand == 1
    assert formula["relation"] in ((6, 1, -4), (-6, -1, 4))
    assert ramanujan_sato_residual(formula, terms=16, dps=100) < mp.mpf("1e-80")



def test_search_ramanujan_sato_rediscovers_cubic_216_formula():
    results = search_ramanujan_sato_series(
        params=(Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)),
        root_min=216,
        root_max=216,
        root_power=1,
        denominator_signs=(1,),
        radicands=(3,),
        terms=8,
        dps=100,
        maxcoeff=1000,
        n_show=5,
        validation_terms=16,
    )

    assert len(results) == 1
    formula = results[0]
    assert formula["term_denominator"] == 216
    assert formula["A"] == 6
    assert formula["B"] == 1
    assert formula["prefactor"].coefficient == Fraction(1, 9)
    assert formula["prefactor"].radicand == 3
    assert formula["relation"] in ((6, 1, -9), (-6, -1, 9))
    assert ramanujan_sato_residual(formula, terms=16, dps=100) < mp.mpf("1e-80")



def test_search_ramanujan_sato_rediscovers_chudnovsky_formula():
    results = search_ramanujan_sato_series(
        params=(Fraction(1, 6), Fraction(1, 2), Fraction(5, 6)),
        root_min=640320,
        root_max=640320,
        root_power=3,
        denominator_signs=(-1,),
        radicands=(10005,),
        terms=10,
        dps=140,
        maxcoeff=5_000_000_000,
        n_show=5,
        validation_terms=16,
    )

    assert len(results) == 1
    formula = results[0]
    assert formula["root"] == 640320
    assert formula["term_denominator"] == -(640320 ** 3)
    assert formula["A"] == 545140134
    assert formula["B"] == 13591409
    assert formula["prefactor"].coefficient == Fraction(1, 4270934400)
    assert formula["prefactor"].radicand == 10005
    assert formula["relation"] == (-545140134, -13591409, 4270934400)
    assert ramanujan_sato_residual(formula, terms=16, dps=140) < mp.mpf("1e-120")



def test_series_converges_to_pi():
    series = build_series(D=-7, a=Fraction(1, 2), b=Fraction(1, 2))
    lam = series['λ']
    A = mp.mpf(series['A'])
    B = mp.mpf(series['B'])
    K = mp.mpf(series['K'].numerator) / mp.mpf(series['K'].denominator)

    mp.mp.dps = 60
    total = mp.mpf('0')
    for n in range(10):
        cn = coeff_ab(Fraction(1, 2), Fraction(1, 2), n)
        cn_mpf = mp.mpf(cn.numerator) / mp.mpf(cn.denominator)
        total += (A * n + B) * cn_mpf * (lam ** n)

    approx = K * total
    assert abs(approx - 1 / mp.pi) < mp.mpf('1e-7')



def test_build_series_real_cm_avoids_cancellation_prefactor():
    series = build_series(D=-4, a=Fraction(1, 2), b=Fraction(1, 2), n_show=5)
    K = series["K"]

    assert max(
        abs(int(series["A"])),
        abs(int(series["B"])),
        abs(K.numerator),
        abs(K.denominator),
        abs(int(series["base"])),
    ) < 999999
    assert _series_residual(series, Fraction(1, 2), Fraction(1, 2), terms=20) < mp.mpf("1e-3")



def test_choose_ab_real_branch_does_not_mutate_candidate_grid():
    assert choose_AB(mp.mpf("0.1"), mp.mpf("1.5"), max_den=64) == (8, -7)



def test_search_integer_series_finds_known_example():
    results = search_integer_series(D_min=-7, D_max=-7, max_den=2)
    assert any(
        r['D'] == -7
        and r['A'] == -10075
        and r['B'] == 9937
        and r['a'] == Fraction(1, 2)
        and r['b'] == Fraction(1, 2)
        for r in results
    )



def test_build_series_is_deterministic_for_known_case():
    params = dict(D=-7, a=Fraction(1, 2), b=Fraction(1, 2))
    s1 = build_series(**params)
    s2 = build_series(**params)

    for key in ('A', 'B', 'K', 'base', 'coeffs'):
        assert s1[key] == s2[key]
    assert abs(s1['λ'] - s2['λ']) < mp.mpf('1e-40')



def test_build_series_with_custom_precision_schedule():
    series = build_series(
        D=-7,
        a=Fraction(1, 2),
        b=Fraction(1, 2),
        dps_schedule=(60, 100, 140),
        stable_repeats=2,
    )
    assert series['A'] == -10075
    assert series['B'] == 9937
    assert series['K'] == Fraction(29, 913396)
    assert series['base'] == 16



def test_lambda_algebraic_data_uses_exact_j_lambda_relation():
    data = lambda_algebraic_data(-7)

    assert data["available"] is True
    assert data["j"] == -3375
    assert data["selected_polynomial"] == (16, -1, 1)
    assert data["selected_degree"] == 2
    assert abs(data["selected_residual"]) < mp.mpf("1e-80")



def test_build_clean_series_quadratic_trace_rewrite_converges():
    series = build_clean_series(
        D=-7,
        a=Fraction(1, 2),
        b=Fraction(1, 2),
        n_show=12,
    )
    clean = series["clean"]

    assert clean["kind"] == "quadratic_trace"
    assert clean["lambda_minpoly"] == (16, -1, 1)
    assert clean["prefactor"] == Fraction(29, 1826792)
    assert clean["term_denominator"] == 256
    assert clean["trace_initial"] == (2, 1)
    assert clean["trace_recurrence"] == (1, -16)
    assert clean["integer_terms"][:6] == [2, 4, -1116, -18800, 2200100, 76268304]

    prefactor = mp.mpf(clean["prefactor"].numerator) / clean["prefactor"].denominator
    total = mp.mpf("0")
    for n, term in enumerate(clean["integer_terms"]):
        total += (series["A"] * n + series["B"]) * term / (
            mp.mpf(clean["term_denominator"]) ** n
        )

    assert abs(prefactor * total - 1 / mp.pi) < mp.mpf("1e-7")



def test_search_clean_integer_series_filters_to_rewrites():
    results = search_clean_integer_series(
        D_min=-8,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=None,
        workers=1,
    )

    assert results
    assert all("clean" in result for result in results)
    assert any(result["D"] == -7 for result in results)



def test_int_base_matches_bruteforce_for_common_parameters():
    def brute_base(a, b, n_max=8, search_max=512):
        for base in range(2, search_max):
            ok = True
            for n in range(1, n_max + 1):
                c = coeff_ab(a, b, n)
                if ((base ** n) * c).denominator != 1:
                    ok = False
                    break
            if ok:
                return base
        return None

    cases = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(2, 3)),
        (Fraction(1, 4), Fraction(3, 4)),
    ]
    for a, b in cases:
        assert int_base(a, b, n_max=8, search_max=512) == brute_base(a, b)



def test_search_integer_series_returns_ranked_scores():
    results = search_integer_series(
        D_min=-12,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=4,
        include_scores=True,
        score_terms=8,
    )
    assert results
    for r in results:
        assert 'score_abs_lambda' in r
        assert 'score_residual' in r
        assert 'score_complexity' in r

    score_keys = [
        (r['score_abs_lambda'], r['score_residual'], r['score_complexity'])
        for r in results
    ]
    assert score_keys == sorted(score_keys)



def test_search_integer_series_two_stage_keeps_known_case():
    results = search_integer_series(
        D_min=-7,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=1,
        include_scores=True,
        score_terms=8,
    )
    assert len(results) == 1
    r = results[0]
    assert r['D'] == -7
    assert r['a'] == Fraction(1, 2)
    assert r['b'] == Fraction(1, 2)
    assert r['A'] == -10075
    assert r['B'] == 9937



def test_iter_integer_series_streams_known_case():
    results = list(
        iter_integer_series(
            D_min=-7,
            D_max=-7,
            max_den=2,
            n_show=3,
            two_stage=True,
            shortlist_size=1,
            include_scores=True,
            workers=1,
        )
    )
    assert len(results) == 1
    r = results[0]
    assert r["D"] == -7
    assert r["a"] == Fraction(1, 2)
    assert r["b"] == Fraction(1, 2)
    assert r["A"] == -10075
    assert r["B"] == 9937
    assert "score_abs_lambda" in r
    assert "score_residual" in r
    assert "score_complexity" in r



def test_search_integer_series_jsonl_resume(tmp_path):
    out = tmp_path / "results.jsonl"
    first = search_integer_series(
        D_min=-7,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=1,
        include_scores=True,
        output_path=out,
        resume=False,
    )
    assert len(first) == 1
    lines = out.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1

    rec = json.loads(lines[0])
    assert rec["D"] == -7
    assert rec["a"] == "1/2"
    assert rec["b"] == "1/2"
    assert rec["A"] == -10075
    assert rec["B"] == 9937
    assert rec["K"] == "29/913396"
    assert "score_abs_lambda" in rec
    assert "score_residual" in rec
    assert "score_complexity" in rec
    assert rec["search_workers"] == 1
    assert "result_key" in rec

    second = search_integer_series(
        D_min=-7,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=1,
        include_scores=True,
        output_path=out,
        resume=True,
    )
    assert second == []
    lines2 = out.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines2) == 1



def test_cli_parsers():
    assert parse_fraction("1/2") == Fraction(1, 2)
    assert parse_fraction("-3/7") == Fraction(-3, 7)
    assert parse_dps_schedule("60,100,140") == (60, 100, 140)
    assert parse_dps_schedule((80, 120)) == (80, 120)



def test_main_build_command(capsys):
    code = main(["build", "--D", "-7", "--a", "1/2", "--b", "1/2", "--n-show", "2"])
    assert code == 0
    out = capsys.readouterr().out
    assert "A        : -10075" in out
    assert "B        : 9937" in out
    assert "K        : 29/913396" in out



def test_main_search_command_writes_jsonl(tmp_path, capsys):
    out_path = tmp_path / "cli_results.jsonl"
    code = main(
        [
            "search",
            "--D-min",
            "-7",
            "--D-max",
            "-7",
            "--max-den",
            "2",
            "--shortlist-size",
            "1",
            "--include-scores",
            "--workers",
            "2",
            "--output-path",
            str(out_path),
            "--limit",
            "1",
        ]
    )
    assert code == 0
    out = capsys.readouterr().out
    assert "D= -7 a=1/2 b=1/2" in out
    assert "results=1 shown=1" in out
    assert out_path.exists()



def test_main_sato_search_rediscovers_9801_formula(capsys):
    code = main(
        [
            "sato-search",
            "--root-min",
            "390",
            "--root-max",
            "400",
            "--radicands",
            "2",
            "--limit",
            "3",
        ]
    )
    assert code == 0
    out = capsys.readouterr().out
    assert "root=396" in out
    assert "A=26390 B=1103" in out
    assert "pref=2*sqrt(2)/9801" in out



def test_main_sato_search_supports_negative_denominator(capsys):
    code = main(
        [
            "sato-search",
            "--params",
            "1/6,1/2,5/6",
            "--root-min",
            "640320",
            "--root-max",
            "640320",
            "--root-power",
            "3",
            "--denominator-sign",
            "negative",
            "--radicands",
            "10005",
            "--terms",
            "10",
            "--dps",
            "140",
            "--maxcoeff",
            "5000000000",
            "--limit",
            "3",
        ]
    )
    assert code == 0
    out = capsys.readouterr().out
    assert "root=640320" in out
    assert "A=545140134 B=13591409" in out
    assert "pref=sqrt(10005)/4270934400" in out



def test_search_integer_series_parallel_matches_sequential():
    kwargs = dict(
        D_min=-20,
        D_max=-7,
        max_den=2,
        n_show=3,
        two_stage=True,
        shortlist_size=6,
        include_scores=True,
        score_terms=8,
    )
    seq = search_integer_series(workers=1, **kwargs)
    par = search_integer_series(workers=2, **kwargs)

    assert len(seq) == len(par)
    seq_key = [(r["D"], r["a"], r["b"], r["A"], r["B"], r["K"], r["base"]) for r in seq]
    par_key = [(r["D"], r["a"], r["b"], r["A"], r["B"], r["K"], r["base"]) for r in par]
    assert seq_key == par_key



def test_search_integer_series_rejects_invalid_workers():
    try:
        search_integer_series(D_min=-7, D_max=-7, max_den=2, workers=0)
    except ValueError as exc:
        assert "workers must be >= 1" in str(exc)
    else:
        raise AssertionError("expected ValueError for workers=0")



def test_search_integer_series_max_abs_filters():
    kwargs = dict(
        D_min=-11,
        D_max=-11,
        max_den=8,
        n_show=3,
        two_stage=True,
        shortlist_size=None,
        workers=1,
    )
    all_results = search_integer_series(**kwargs)
    assert all_results
    assert any(abs(int(r["A"])) > 5000 for r in all_results)

    filtered = search_integer_series(max_abs_A=5000, **kwargs)
    assert filtered
    assert all(abs(int(r["A"])) <= 5000 for r in filtered)



def test_search_integer_series_max_abs_all_and_k_den_filter():
    kwargs = dict(
        D_min=-11,
        D_max=-11,
        max_den=8,
        n_show=3,
        two_stage=True,
        shortlist_size=None,
        workers=1,
    )
    filtered = search_integer_series(max_abs_all=99999, max_abs_K_den=90000, **kwargs)
    assert filtered
    for r in filtered:
        assert abs(int(r["A"])) <= 99999
        assert abs(int(r["B"])) <= 99999
        assert abs(r["K"].numerator) <= 99999
        assert abs(r["K"].denominator) <= 90000
        assert abs(int(r["base"])) <= 99999



def test_search_integer_series_exclude_trivial():
    kwargs = dict(
        D_min=-39,
        D_max=-39,
        max_den=7,
        n_show=3,
        two_stage=True,
        shortlist_size=None,
        workers=1,
    )
    all_results = search_integer_series(**kwargs)
    assert all_results
    assert any(int(r["A"]) == -1 and int(r["B"]) == 1 for r in all_results)

    filtered = search_integer_series(exclude_trivial=True, **kwargs)
    assert all(not (int(r["A"]) == -1 and int(r["B"]) == 1) for r in filtered)
    assert filtered == []



def test_search_integer_series_rejects_negative_abs_limit():
    try:
        search_integer_series(D_min=-7, D_max=-7, max_den=2, max_abs_all=-1)
    except ValueError as exc:
        assert "absolute-value limits must be >= 0" in str(exc)
    else:
        raise AssertionError("expected ValueError for negative max_abs_all")



def test_ordered_unique_ab_pairs_remove_redundancy():
    pairs = _ordered_unique_ab_pairs(max_den=4)
    assert pairs == [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(2, 3)),
        (Fraction(1, 4), Fraction(3, 4)),
    ]



def test_search_integer_series_ab_pairs_are_canonicalized():
    results = search_integer_series(
        D_min=-7,
        D_max=-7,
        max_den=99,
        ab_pairs=[
            (Fraction(2, 4), Fraction(2, 4)),
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(2, 4), Fraction(2, 4)),
        ],
        two_stage=True,
        shortlist_size=None,
        workers=1,
    )
    assert len(results) == 1
    assert results[0]["a"] == Fraction(1, 2)
    assert results[0]["b"] == Fraction(1, 2)



def test_clean_lambda_rewrite_rejects_unit_modulus_without_lambda_value():
    series = {
        "D": -3,
        "A": 1,
        "B": 1,
        "K": Fraction(1, 1),
        "base": 16,
        "coeffs": [1, 4, 36],
    }

    assert clean_lambda_power_rewrite(series, algebraic_data=lambda_algebraic_data(-3)) is None



