import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "A random component tree: hydrate recovers from an exception (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
		"pre": "",
		"post": "<nav>post</nav>",
		"target": "output",
		"trailing": "",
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
			"c1",
			"h4",
			"c6",
			"h9",
			"boom",
			"root",
			"c1",
			"h4",
			"c6",
			"h9",
			"boom"
		],
		"warnings": 0,
		"again": true,
		"dom": "<q>b0</q><p>a0</p><em>failed</em><em>failed</em><s>never</s><h4>end</h4>",
		"events": [
			"other body",
			"document 0",
			"other window",
			"window 0"
		],
		"ran": [
			"e0"
		],
		"intros": [
			"h4"
		],
		"old": false,
		"after": [
			{
				"dom": "<q>b0</q><p>a1</p><em>failed</em><em>failed</em><s>never</s><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<q>b1</q><p>a1</p><em>failed</em><em>failed</em><s>never</s><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<q>b1</q><p>a2</p><em>failed</em><em>failed</em><s>never</s><h4>end</h4>",
				"evals": 2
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
