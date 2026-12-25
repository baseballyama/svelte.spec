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
			"c2",
			"c7",
			"h8",
			"root",
			"c2",
			"c7",
			"h8"
		],
		"warnings": 1,
		"again": true,
		"dom": "<i>t1</i><i>t3</i><em>failed</em><h4>end</h4>",
		"events": [
			"other body",
			"body 2",
			"other window"
		],
		"ran": [
			"e0",
			"e2"
		],
		"intros": [
			"h4"
		],
		"old": false,
		"after": [
			{
				"dom": "<i>t1</i><i>t3</i><em>failed</em><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<i>t1</i><i>t3</i><em>failed</em><h4>end</h4>",
				"evals": 0
			},
			{
				"dom": "<i>t1</i><i>t3</i><em>failed</em><h4>end</h4>",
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
