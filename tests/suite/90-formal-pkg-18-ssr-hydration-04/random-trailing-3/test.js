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
		"trailing": "<del></del>",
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
			"c4",
			"c7",
			"c10",
			"root",
			"c2",
			"c4",
			"c7",
			"c10"
		],
		"warnings": 1,
		"again": true,
		"dom": "<b>b0</b><div><u>t1</u><i>t3</i><b>a0</b><u>t5</u><b>t6</b><u>t8</u><b>t9</b><p>t11</p><i>t12</i></div><h4>end</h4>",
		"events": [
			"other body",
			"body 0",
			"body 10",
			"document 0",
			"document 7",
			"document 10",
			"other window"
		],
		"ran": [
			"e10"
		],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<b>b0</b><div><u>t1</u><i>t3</i><b>a1</b><u>t5</u><b>t6</b><u>t8</u><b>t9</b><p>t11</p><i>t12</i></div><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<b>b1</b><div><u>t1</u><i>t3</i><b>a1</b><u>t5</u><b>t6</b><u>t8</u><b>t9</b><p>t11</p><i>t12</i></div><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<b>b1</b><div><u>t1</u><i>t3</i><b>a2</b><u>t5</u><b>t6</b><u>t8</u><b>t9</b><p>t11</p><i>t12</i></div><h4>end</h4>",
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
