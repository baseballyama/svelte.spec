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
			"boom",
			"root",
			"boom",
			"c7"
		],
		"warnings": 0,
		"again": true,
		"dom": "<p>a0</p><s>never</s><u>t6</u><u>b0</u><q>t8</q><h4>end</h4>",
		"events": [
			"other body",
			"document 0",
			"other window",
			"window 0"
		],
		"ran": [
			"e7"
		],
		"intros": [
			"h4",
			"q"
		],
		"old": false,
		"after": [
			{
				"dom": "<p>a1</p><s>never</s><u>t6</u><u>b0</u><q>t8</q><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<p>a1</p><s>never</s><u>t6</u><u>b1</u><q>t8</q><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<p>a2</p><s>never</s><u>t6</u><u>b1</u><q>t8</q><h4>end</h4>",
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
