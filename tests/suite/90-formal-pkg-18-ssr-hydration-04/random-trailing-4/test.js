import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.trailing', 'hydrate.mismatch.warning', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "A random component tree: hydrate recovers from nodes after the content (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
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
			"root"
		],
		"warnings": 1,
		"again": true,
		"dom": "<q>t1</q><q>a0</q><div><q>t2</q><div><b>a0</b><div><u>b0</u><p>t3</p><i>t4</i><q>t5</q></div><div><i>a0</i><b>t6</b></div></div></div><h4>end</h4>",
		"events": [
			"other body",
			"body 0",
			"document 0",
			"other window"
		],
		"ran": [
			"e0"
		],
		"intros": [
			"h4",
			"i",
			"i",
			"p",
			"q",
			"q"
		],
		"old": false,
		"after": [
			{
				"dom": "<q>t1</q><q>a1</q><div><q>t2</q><div><b>a1</b><div><u>b0</u><p>t3</p><i>t4</i><q>t5</q></div><div><i>a1</i><b>t6</b></div></div></div><h4>end</h4>",
				"evals": 4
			},
			{
				"dom": "<q>t1</q><q>a1</q><div><q>t2</q><div><b>a1</b><div><u>b1</u><p>t3</p><i>t4</i><q>t5</q></div><div><i>a1</i><b>t6</b></div></div></div><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<q>t1</q><q>a2</q><div><q>t2</q><div><b>a2</b><div><u>b1</u><p>t3</p><i>t4</i><q>t5</q></div><div><i>a2</i><b>t6</b></div></div></div><h4>end</h4>",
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
