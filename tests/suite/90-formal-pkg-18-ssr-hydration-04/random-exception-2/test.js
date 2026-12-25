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
		"intro": false,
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
			"boom",
			"root",
			"boom"
		],
		"warnings": 0,
		"again": true,
		"dom": "<i>b0</i><s>never</s><u>b0</u><h4>end</h4>",
		"events": [
			"other body",
			"other window"
		],
		"ran": [],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<i>b0</i><s>never</s><u>b0</u><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<i>b1</i><s>never</s><u>b1</u><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<i>b1</i><s>never</s><u>b1</u><h4>end</h4>",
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
