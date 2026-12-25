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
		"intro": false,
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
			"c3",
			"h11",
			"root",
			"c3",
			"h11"
		],
		"warnings": 1,
		"again": true,
		"dom": "<b>t1</b><em>failed</em><h4>end</h4>",
		"events": [
			"other body",
			"body 0",
			"other window"
		],
		"ran": [
			"e0"
		],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<b>t1</b><em>failed</em><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<b>t1</b><em>failed</em><h4>end</h4>",
				"evals": 0
			},
			{
				"dom": "<b>t1</b><em>failed</em><h4>end</h4>",
				"evals": 1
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
