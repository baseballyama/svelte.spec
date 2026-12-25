import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.trailing', 'hydrate.mismatch.warning', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "A random component tree: hydrate recovers from nodes after the content (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
		"pre": "<header>pre</header>",
		"post": "",
		"target": "output",
		"trailing": "tail",
		"insert": null,
		"anchor": false,
		"sets": [
			[
				"a",
				"a1"
			],
			[
				"b",
				"b1"
			],
			[
				"a",
				"a2"
			]
		],
		"async": false
	}, {
		"log": [
			"root",
			"h4",
			"c5",
			"root",
			"h4",
			"c5"
		],
		"warnings": 1,
		"again": true,
		"dom": "<p>b0</p><i>t1</i><div><q>a0</q><u>t2</u><em>failed</em><q>b0</q><p>t6</p><u>a0</u><u>t7</u></div><h4>end</h4>",
		"events": [
			"other body",
			"body 5",
			"document 0",
			"other window",
			"window 5"
		],
		"ran": [
			"e0"
		],
		"intros": [
			"h4",
			"p"
		],
		"old": false,
		"after": [
			{
				"dom": "<p>b0</p><i>t1</i><div><q>a1</q><u>t2</u><em>failed</em><q>b0</q><p>t6</p><u>a1</u><u>t7</u></div><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<p>b1</p><i>t1</i><div><q>a1</q><u>t2</u><em>failed</em><q>b1</q><p>t6</p><u>a1</u><u>t7</u></div><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<p>b1</p><i>t1</i><div><q>a2</q><u>t2</u><em>failed</em><q>b1</q><p>t6</p><u>a2</u><u>t7</u></div><h4>end</h4>",
				"evals": 3
			}
		],
		"unmounted": {
			"dom": "",
			"events": [
				"other body",
				"other window"
			]
		}
	})
});
