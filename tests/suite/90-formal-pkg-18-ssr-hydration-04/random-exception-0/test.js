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
			"boom",
			"c3",
			"h7"
		],
		"warnings": 0,
		"again": true,
		"dom": "<q>t1</q><s>never</s><div><p>t2</p><p>b0</p><q>a0</q><b>a0</b><i>t4</i><i>t5</i><em>failed</em><div><u>a0</u></div></div><h4>end</h4>",
		"events": [
			"other body",
			"body 0",
			"body 3",
			"document 3",
			"other window",
			"window 0",
			"window 3"
		],
		"ran": [
			"e0",
			"e3"
		],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<q>t1</q><s>never</s><div><p>t2</p><p>b0</p><q>a1</q><b>a1</b><i>t4</i><i>t5</i><em>failed</em><div><u>a1</u></div></div><h4>end</h4>",
				"evals": 4
			},
			{
				"dom": "<q>t1</q><s>never</s><div><p>t2</p><p>b1</p><q>a1</q><b>a1</b><i>t4</i><i>t5</i><em>failed</em><div><u>a1</u></div></div><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<q>t1</q><s>never</s><div><p>t2</p><p>b1</p><q>a2</q><b>a2</b><i>t4</i><i>t5</i><em>failed</em><div><u>a2</u></div></div><h4>end</h4>",
				"evals": 4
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
