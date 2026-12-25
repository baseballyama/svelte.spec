import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.mismatch.trailing', 'hydrate.mismatch.warning', 'api.hydrate.mismatch-recover'],
	description: "When a text follows a component at the end of the content, before the end marker, hydrate emits hydration_mismatch and mounts the component (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"pre": "",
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
			"child",
			"root",
			"child"
		],
		"warnings": 1,
		"again": true,
		"dom": "<p>x</p><u>a0</u>",
		"events": [
			"root",
			"child"
		],
		"ran": [],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<p>x</p><u>a1</u>",
				"evals": 1
			},
			{
				"dom": "<p>x</p><u>a1</u>",
				"evals": 0
			},
			{
				"dom": "<p>x</p><u>a2</u>",
				"evals": 1
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
