"""Unit tests for mpp_lab.py (non-circular mathematical & exact-arithmetic checks)."""

from fractions import Fraction
import itertools
import unittest
import numpy as np

from mpp_lab import (
    DiscreteProcess,
    FastMarkovGridProcess,
    empirical_snell_from_trajectories,
    evaluate_policy_on_trajectories,
    nullspace_fooling_process,
    to_frac,
)


def enumerate_all_stopping_times(proc: DiscreteProcess):
    """Brute-force enumerate EVERY valid F_t-stopping time on a small process."""
    n = proc.horizon
    # Decide recursively at each atom whether to stop or continue.
    atoms_by_t = [list(proc.atoms[t].keys()) for t in range(n)]

    # Build tree of decisions: at root atoms (t=0), either stop at 0 or recurse to children.
    def gen_subtree(t: int, atom):
        if t == n:
            yield {i: n for i in proc.atoms[n][atom]}
            return
        # Option 1: stop at time t on this atom
        yield {i: t for i in proc.atoms[t][atom]}
        # Option 2: continue to children
        child_gens = [list(gen_subtree(t + 1, ch)) for ch in proc.children[t][atom]]
        for combo in itertools.product(*child_gens):
            merged = {}
            for d in combo:
                merged.update(d)
            yield merged

    root_gens = [list(gen_subtree(0, r)) for r in proc.atoms[0]]
    for combo in itertools.product(*root_gens):
        merged = {}
        for d in combo:
            merged.update(d)
        yield tuple(merged[i] for i in range(proc.num_outcomes))


class TestDiscreteProcessCore(unittest.TestCase):
    def test_true_martingale(self):
        # Symmetric random walk for n=3
        proc = DiscreteProcess.from_binary_drifts(horizon=3, x0=0, step_size=1)
        self.assertTrue(proc.is_true_martingale())
        snell = proc.snell_envelope()
        self.assertEqual(snell.sup_val, Fraction(0))
        self.assertEqual(snell.inf_val, Fraction(0))
        self.assertEqual(snell.max_abs_gap, Fraction(0))

        doob = proc.doob_decomposition()
        self.assertEqual(doob.predictable_l1_drift, Fraction(0))
        self.assertEqual(doob.expected_sup_abs_a, Fraction(0))

        thr = proc.evaluate_threshold_hitting_times()
        self.assertEqual(thr["two_sided_max_abs_gap"], Fraction(0))

        st = proc.evaluate_space_time_markov_hitting_times()
        self.assertEqual(st["max_abs_gap"], Fraction(0))

        for metric in ("l1_sup", "l1_sum", "l1_max", "linf"):
            d = proc.distance_to_martingales(metric=metric)
            self.assertAlmostEqual(d["distance"], 0.0, places=10)

    def test_snell_matches_bruteforce_all_stopping_times(self):
        # Asymmetric non-martingale tree with n=3
        drifts = {
            (): Fraction(1, 5),
            (1,): Fraction(-1, 2),
            (-1,): Fraction(1, 3),
            (1, 1): Fraction(2, 3),
            (1, -1): Fraction(-1, 4),
            (-1, 1): Fraction(-3, 5),
            (-1, -1): Fraction(1, 7),
        }
        proc = DiscreteProcess.from_binary_drifts(
            horizon=3, x0=Fraction(1, 10), step_size=Fraction(1, 2), drifts=drifts
        )
        snell = proc.snell_envelope()

        all_taus = list(enumerate_all_stopping_times(proc))
        self.assertGreater(len(all_taus), 20)
        vals = []
        for tau in all_taus:
            res = proc.evaluate_stopping_time(tau, verify_adapted=True, verify_telescoping=True)
            vals.append(res.expected_value)

        self.assertEqual(snell.sup_val, max(vals))
        self.assertEqual(snell.inf_val, min(vals))
        self.assertEqual(
            snell.max_abs_gap, max(abs(v - proc.e_x0) for v in vals)
        )

    def test_doob_decomposition_properties(self):
        drifts = {
            (): Fraction(1, 4),
            (1,): Fraction(-1, 2),
            (-1,): Fraction(3, 8),
        }
        proc = DiscreteProcess.from_binary_drifts(
            horizon=2, x0=Fraction(0), step_size=1, drifts=drifts
        )
        doob = proc.doob_decomposition()

        # Verify M_t is an exact martingale on the same filtration
        m_proc = DiscreteProcess(proc.weights, doob.m_values, obs=proc.obs)
        self.assertTrue(m_proc.is_true_martingale())

        # Verify A_t is predictable: A_{t+1} is constant on every F_t-atom
        for t in range(proc.horizon):
            for atom, idxs in proc.atoms[t].items():
                a_vals_at_atom = {doob.a_values[i][t + 1] for i in idxs}
                self.assertEqual(len(a_vals_at_atom), 1)

        # Verify fundamental inequality: max_abs_gap <= D_1(X)
        snell = proc.snell_envelope()
        self.assertLessEqual(snell.max_abs_gap, doob.predictable_l1_drift)

    def test_alternating_sequence_drift_ratio(self):
        # Deterministic alternating sequence X_t = (-1)^t * delta for t = 0..n
        # X_0 = delta, X_1 = -delta, X_2 = delta, ...
        # D_1(X) = 2 * n * delta, sup_T |E[X_T] - E[X_0]| = 2 * delta -> ratio = n
        delta = Fraction(1, 3)
        for n in (1, 2, 5, 10):
            vals = [delta if t % 2 == 0 else -delta for t in range(n + 1)]
            proc = DiscreteProcess([1], [vals])
            snell = proc.snell_envelope()
            doob = proc.doob_decomposition()
            self.assertEqual(snell.max_abs_gap, 2 * delta)
            self.assertEqual(doob.predictable_l1_drift, 2 * n * delta)
            self.assertEqual(doob.predictable_l1_drift / snell.max_abs_gap, Fraction(n))

            # Analytical distance to true martingales (constant M_t = c):
            # inf_c max_t |X_t - c| = delta (at c = 0).
            d_linf = proc.distance_to_martingales(metric="linf")
            self.assertAlmostEqual(d_linf["distance"], float(delta), places=10)
            d_l1sup = proc.distance_to_martingales(metric="l1_sup")
            self.assertAlmostEqual(d_l1sup["distance"], float(delta), places=10)
            # With fix_m0=True, M_t = delta everywhere -> max_t |X_t - delta| = 2*delta
            d_fixed = proc.distance_to_martingales(metric="l1_sup", fix_m0=True)
            self.assertAlmostEqual(d_fixed["distance"], float(2 * delta), places=10)

    def test_lp_martingale_output_is_true_martingale(self):
        drifts = {
            (): Fraction(1, 3),
            (1,): Fraction(-2, 5),
            (-1,): Fraction(1, 2),
        }
        proc = DiscreteProcess.from_binary_drifts(
            horizon=2, x0=0, step_size=1, drifts=drifts
        )
        for metric in ("l1_sup", "l1_sum", "l1_max", "linf"):
            res = proc.distance_to_martingales(metric=metric)
            self.assertLess(res["duality_gap"], 1e-10)
            self.assertLess(res["max_martingale_residual"], 1e-10)
            self.assertAlmostEqual(res["distance"], res["dual_value"], places=10)
            m_atoms = res["m_atoms"]
            # Check martingale identity E[M_{t+1} | F_t] = M_t
            for t in range(proc.horizon):
                for atom in proc.atoms[t]:
                    p_parent = float(proc.atom_probs[t][atom])
                    exp_next = sum(
                        (float(proc.atom_probs[t + 1][ch]) / p_parent)
                        * m_atoms[t + 1][ch]
                        for ch in proc.children[t][atom]
                    )
                    self.assertAlmostEqual(exp_next, m_atoms[t][atom], places=10)

    def test_strict_exact_rejects_float(self):
        with self.assertRaises(TypeError):
            DiscreteProcess.from_paths([(0.5, [0, 1]), (0.5, [0, -1])], strict_exact=True)
        # Exact Fraction succeeds
        p = DiscreteProcess.from_paths(
            [(Fraction(1, 2), [0, 1]), (Fraction(1, 2), [0, -1])], strict_exact=True
        )
        self.assertTrue(p.is_true_martingale())

    def test_non_markov_one_step_vs_space_time_hitting(self):
        # Construct a simple non-Markov process with E[X_{t+1} | X_t] = X_t for all t,
        # yet a space-time hitting time T = inf{t : (t, X_t) in A} exploits it!
        # Paths (4 equiprobable paths, n=3):
        #   Path A (1/4): 0 -> 1 -> 0 -> 1
        #   Path B (1/4): 0 -> 1 -> 0 -> 1  (wait, let's make X_1 distinguish path to X_2=0!)
        # Actually:
        #   1/4: 0 ->  1 -> 0 ->  1
        #   1/4: 0 -> -1 -> 0 -> -1
        #   1/4: 0 ->  1 -> 2 ->  2
        #   1/4: 0 -> -1 -> -2 -> -2
        # Check E[X_1 | X_0=0] = 0.
        # Check E[X_2 | X_1=1] = (0+2)/2 = 1; E[X_2 | X_1=-1] = (0-2)/2 = -1.
        # Check E[X_3 | X_2=0] = (1 + (-1))/2 = 0; E[X_3 | X_2=2] = 2; E[X_3 | X_2=-2] = -2.
        # So E[X_{t+1} | X_t] = X_t EVERYWHERE (all one-step Markov probes have 0 gap!).
        # NOW take space-time hitting time A = {(1, 1)}: stop at t=1 if X_1 = 1!
        # Paths with X_1 = 1 stop at t=1 (value 1); paths with X_1 = -1 continue to t=3:
        #   0 -> -1 -> 0 -> -1 (val -1) and 0 -> -1 -> -2 -> -2 (val -2) -> avg -3/2!
        # Wait: E[X_T] = 1/2 * (1) + 1/4 * (-1) + 1/4 * (-2) = 1/2 - 3/4 = -1/4 != 0!
        paths = [
            (Fraction(1, 4), [0, 1, 0, 1]),
            (Fraction(1, 4), [0, -1, 0, -1]),
            (Fraction(1, 4), [0, 1, 2, 2]),
            (Fraction(1, 4), [0, -1, -2, -2]),
        ]
        proc = DiscreteProcess.from_paths(paths)
        probes = proc.evaluate_one_step_markov_probes()
        self.assertEqual(probes["subset_max_abs_gap"], Fraction(0))

        st = proc.evaluate_space_time_markov_hitting_times()
        self.assertEqual(st["max_abs_gap"], Fraction(1, 4))

    def test_fast_markov_grid_matches_exact(self):
        # 3-state Markov chain, n=3
        vals = np.array([-1.0, 0.0, 1.0])
        init = np.array([0.25, 0.5, 0.25])
        P0 = np.array(
            [
                [0.5, 0.5, 0.0],
                [0.25, 0.25, 0.5],
                [0.0, 0.5, 0.5],
            ]
        )
        P1 = np.array(
            [
                [0.75, 0.25, 0.0],
                [0.5, 0.25, 0.25],
                [0.0, 0.25, 0.75],
            ]
        )
        transitions = np.stack([P0, P1], axis=0)
        fast = FastMarkovGridProcess(vals, init, transitions)
        fast_snell = fast.snell_dp()
        fast_chk = fast.checklist_violation()

        # Build exact DiscreteProcess for the same chain
        paths = []
        for s0 in range(3):
            for s1 in range(3):
                for s2 in range(3):
                    p = (
                        to_frac(init[s0])
                        * to_frac(P0[s0, s1])
                        * to_frac(P1[s1, s2])
                    )
                    if p > 0:
                        paths.append(
                            (p, [to_frac(vals[s0]), to_frac(vals[s1]), to_frac(vals[s2])])
                        )
        exact = DiscreteProcess.from_paths(paths)
        exact_snell = exact.snell_envelope()
        exact_probes = exact.evaluate_one_step_markov_probes()

        self.assertAlmostEqual(fast_snell["sup_val"], float(exact_snell.sup_val), places=12)
        self.assertAlmostEqual(fast_snell["inf_val"], float(exact_snell.inf_val), places=12)
        self.assertAlmostEqual(
            fast_chk["max_checklist_gap"],
            float(exact_probes["singleton_max_abs_gap"]),
            places=12,
        )
        self.assertAlmostEqual(
            fast.evaluate_policy(fast_snell["stop_u"]),
            float(exact_snell.sup_val),
            places=12,
        )

        # Smoke test for empirical Snell + unbiased out-of-sample evaluation
        rng = np.random.default_rng(42)
        tr_states, tr_values = fast.sample_trajectories(4000, rng=rng)
        te_states, te_values = fast.sample_trajectories(4000, rng=rng)
        emp = empirical_snell_from_trajectories(tr_states, tr_values, num_states=3)
        oos_val = evaluate_policy_on_trajectories(te_states, te_values, emp["stop_u"])
        exact_policy_val = fast.evaluate_policy(emp["stop_u"])
        self.assertAlmostEqual(oos_val, exact_policy_val, delta=0.05)
        self.assertAlmostEqual(exact_policy_val, fast_snell["sup_val"], delta=0.02)

    def test_peacock_checker_and_nullspace_fooler(self):
        # A simple peacock that is NOT a martingale:
        # X_0 = 0, X_1 in {-1, +1} uniform, X_2 = -X_1 (so X_1 and X_2 have identical marginals!)
        paths = [
            (Fraction(1, 2), [0, 1, -1]),
            (Fraction(1, 2), [0, -1, 1]),
        ]
        proc = DiscreteProcess.from_paths(paths)
        pk = proc.is_peacock()
        self.assertTrue(pk["is_peacock"])
        self.assertFalse(proc.is_true_martingale())
        self.assertEqual(proc.snell_envelope().max_abs_gap, Fraction(1))

        # Nullspace fooler on binary tree n=4 (2^4 - 1 = 15 nodes) against 10 stopping times
        base = DiscreteProcess.from_binary_drifts(horizon=4, x0=0, step_size=1)
        taus = [
            tuple([t] * base.num_outcomes) for t in range(1, 5)
        ] + [
            # Stop at t=1 if first bit = 1 else n
            tuple(1 if base.obs[i][1] == 1 else 4 for i in range(base.num_outcomes)),
            tuple(2 if base.obs[i][2] == 1 else 4 for i in range(base.num_outcomes)),
            tuple(3 if base.obs[i][3] == 1 else 4 for i in range(base.num_outcomes)),
        ]
        nf = nullspace_fooling_process(horizon=4, checklist_taus=taus, step_size=0)
        self.assertTrue(all(g == Fraction(0) for g in nf["checklist_gaps"]))
        self.assertGreater(nf["snell"].max_abs_gap, Fraction(0))
        lo, hi = nf["process"].value_bounds()
        self.assertGreaterEqual(lo, Fraction(-1))
        self.assertLessEqual(hi, Fraction(1))


class TestTheoryVerifications(unittest.TestCase):
    def test_positive_theory_exact_theorems(self):
        from verify_positive_theory import (
            verify_example_2_4_closure_trap,
            verify_lemma_2_2_partition_sum,
            verify_theorem_2_3_partition_checklist,
            verify_theorem_3_2_oracle_equivalence,
            verify_theorem_3_3_sharp_drift_ratios,
            verify_theorem_3_4_snell_midpoint,
        )

        self.assertTrue(all(v["tight"] for v in verify_lemma_2_2_partition_sum().values()))
        t23 = verify_theorem_2_3_partition_checklist()
        self.assertTrue(all(r["osc_exact_equality"] for r in t23["even_tightness"]))
        self.assertTrue(all(r["gamma_exact_equality"] for r in t23["odd_n1_tightness"]))
        self.assertTrue(verify_example_2_4_closure_trap()["verified"])
        self.assertTrue(verify_theorem_3_2_oracle_equivalence()["verified"])
        t33 = verify_theorem_3_3_sharp_drift_ratios()
        self.assertEqual(len(t33["part1_2n"]), 5)
        t34 = verify_theorem_3_4_snell_midpoint()
        self.assertTrue(all(c["identity_exact"] for c in t34["cases"]))

    def test_positive_theory_algorithms(self):
        from verify_positive_theory import (
            benchmark_theorem_2_5_lipschitz_bins,
            benchmark_theorem_4_1_clipped_patching,
        )

        t25 = benchmark_theorem_2_5_lipschitz_bins()
        self.assertTrue(all(r["bound_holds"] for r in t25["bin_sweep"]))
        t41 = benchmark_theorem_4_1_clipped_patching()
        for m in t41["modes"].values():
            self.assertLessEqual(m["final_H_drift_sum"], m["eps"] + 1e-12)
            self.assertLessEqual(m["max_abs_mu_hat"], t41["R"] + 1e-12)

    def test_separation_theory_all_constructions(self):
        from verify_separation_theory import run_all_separation_verifications

        res = run_all_separation_verifications()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Separation verification failed for {key}")


class TestPhase2Verifications(unittest.TestCase):
    def test_phase2_positive_exact_and_lp(self):
        from verify_phase2_positive import (
            verify_example_p2_7_b_blowup,
            verify_lemma_p2_1_supermartingale_variance,
            verify_op2_coupled_duality_and_boosting,
            verify_theorem_p2_8_distributional_superhedging,
        )

        self.assertTrue(verify_lemma_p2_1_supermartingale_variance()["verified"])
        op2 = verify_op2_coupled_duality_and_boosting()
        self.assertTrue(op2["verified"])
        self.assertGreater(op2["ttv_boosting_pass_branch"]["rounds_used"], 0)
        self.assertTrue(verify_example_p2_7_b_blowup()["verified"])
        t28 = verify_theorem_p2_8_distributional_superhedging()
        self.assertTrue(t28["verified"])
        self.assertGreater(t28["primal_dist"], 0.1)

    def test_phase2_separations_all(self):
        from verify_phase2_separations import run_all_phase2_separations

        res = run_all_phase2_separations()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 2 separation verification failed for {key}")


class TestPhase3Verifications(unittest.TestCase):
    def test_phase3_positive_op2_op3_op4(self):
        from verify_phase3 import (
            verify_lemma_p3_2a_mwu_regret,
            verify_op2_prime_quota_subsampled_snell,
            verify_theorem_p3_2_constructive_fh_dichotomy,
            verify_theorem_p3_3_sparse_martingale_dichotomy,
            verify_theorem_p3_4_nonmarkov_barrier_checklist,
            verify_theorem_p3_5_and_cor_p3_6_path_features,
        )

        op2p = verify_op2_prime_quota_subsampled_snell()
        self.assertTrue(op2p["verified"])
        self.assertTrue(
            all(r["quota_event_Q_rate"] == 1.0 for r in op2p["dense_chain_linear_M_scaling"])
        )

        self.assertTrue(verify_lemma_p3_2a_mwu_regret()["verified"])

        t32 = verify_theorem_p3_2_constructive_fh_dichotomy()
        self.assertTrue(t32["verified"])
        self.assertGreater(t32["pass_branch"]["rounds_used"], 0)
        self.assertGreater(t32["refute_branch"]["min_superhedge_margin"], 0.0)
        self.assertGreater(t32["refute_branch"]["min_wealth_floor"], -2.0)
        self.assertTrue(t32["soundness_converse_lp"]["converse_holds"])

        t33 = verify_theorem_p3_3_sparse_martingale_dichotomy()
        self.assertTrue(t33["verified"])
        self.assertLess(t33["pass_branch"]["exact_martingale_residual"], 1e-10)
        self.assertTrue(t33["pass_branch"]["mixture_strictly_improves_over_nu0"])
        self.assertLess(
            t33["refute_branch"]["halted_at_round"], t33["refute_branch"]["K_max"]
        )

        t34 = verify_theorem_p3_4_nonmarkov_barrier_checklist()
        self.assertTrue(t34["verified"])
        self.assertTrue(t34["exact_atom_quantile_lemma"]["le_1_exact"])

        t35 = verify_theorem_p3_5_and_cor_p3_6_path_features()
        self.assertTrue(t35["verified"])

    def test_phase3_op1prime_and_burnin_all(self):
        from verify_phase3 import run_all_phase3_op1prime

        res = run_all_phase3_op1prime()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 3 OP1' verification failed for {key}")
        self.assertEqual(
            len(res["op1_prime_caterpillar_dual_witnesses_and_lp"]["exact_dual_witnesses_n1_to_8"]),
            8,
        )


class TestPhase4Verifications(unittest.TestCase):
    def test_phase4_frontiers_b_and_c1_all(self):
        from verify_phase4 import run_all_phase4_online_friction

        res = run_all_phase4_online_friction()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 4 B/C1 verification failed for {key}")
        self.assertTrue(
            all(
                r["ge_quarter_exact"]
                for r in res["frontier_b_thm_p4_2_endogenous_bins"]["part1_deterministic_breakdown"]
            )
        )
        self.assertTrue(
            all(
                r["exact_equality"]
                for r in res["frontier_c1_thm_p4_4_friction_midpoint"]["parts_1_2_exact_friction_identity"]
            )
        )
        self.assertEqual(
            res["frontier_c1_thm_p4_5_tv_trinity"]["part3_n2_unbounded_blowup"][-1]["exact_ratio"],
            "199/2",
        )

    def test_phase4_frontiers_a_and_c2_all(self):
        from verify_phase4 import run_all_phase4_lp_multidim

        res = run_all_phase4_lp_multidim()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 4 A/C2 verification failed for {key}")
        self.assertEqual(
            res["frontier_c2_thm_p4_4_deterministic_jung"]["part2_l1_d3_tetrahedron"]["exact_ratio"],
            "3/4",
        )
        self.assertTrue(
            res["frontier_c2_thm_p4_5_stochastic_1_summing_explosion"]["p4_c2c_d2_spherical_net_64"][
                "exceeds_jung_ceiling_1_over_sqrt2"
            ]
        )
        self.assertEqual(
            [
                r["exact_l1_ratio"]
                for r in res["frontier_c2_thm_p4_5_stochastic_1_summing_explosion"][
                    "p4_c2d_l1_rademacher_d2_to_6"
                ]
            ],
            ["1", "1", "4/3", "4/3", "8/5"],
        )


class TestPhase5Verifications(unittest.TestCase):
    def test_phase5_peak_a_cftap_and_lmsr(self):
        from verify_phase5 import run_all_phase5_cftap

        res = run_all_phase5_cftap()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 5 Peak A verification failed for {key}")
        self.assertGreater(res["peak_a_thm_p5_1_entropic_ftap"]["pass_branch"]["rounds_used"], 0)
        self.assertEqual(
            res["peak_a_thm_p5_1_entropic_ftap"]["arbitrage_branch"]["outcome"], "ARBITRAGE"
        )
        self.assertGreater(
            res["peak_a_thm_p5_2_kappa_good_deal_ftap"]["pass_branch"]["rounds_used"], 0
        )
        self.assertEqual(
            res["peak_a_thm_p5_2_kappa_good_deal_ftap"]["minimax_lp_and_dmw_limit"][
                "kappa_17_dmw_exact_emm_val"
            ],
            0.0,
        )
        self.assertEqual(
            [
                r["exact_kappa_EMM"]
                for r in res["peak_a_thm_p5_3_pricing_kernel_separations"][
                    "part1_parity_noise_exact"
                ]
            ],
            ["7", "15", "31"],
        )

    def test_phase5_peak_b_banach_and_h5(self):
        from verify_phase5 import run_all_phase5_banach

        res = run_all_phase5_banach()
        for key, val in res.items():
            self.assertTrue(val["verified"], f"Phase 5 Peak B verification failed for {key}")
        self.assertEqual(
            res["peak_b_thm_p5_b5_h5_n3_phase_transition"]["exact_sign_certificate_value"],
            "16/5",
        )
        self.assertGreaterEqual(
            res["peak_b_thm_p5_b5_h5_n3_phase_transition"]["LP_kappa3_ratio"],
            16.0 / 15.0 - 1e-5,
        )
        self.assertEqual(
            [
                r["exact_half_pi1_l1"]
                for r in res["peak_b_thm_p5_b4_classical_pi1_and_odd"]["classical_table_d1_to_8"]
            ],
            ["1/2", "1", "1", "4/3", "4/3", "8/5", "8/5", "64/35"],
        )


if __name__ == "__main__":
    unittest.main()
