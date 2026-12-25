import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.mismatch.trailing', 'hydrate.mismatch.warning', 'api.hydrate.mismatch-recover'],
	description: "When a text follows an {@html} tag at the end of the content, before the end marker, hydrate emits hydration_mismatch and mounts the component (hydrate only: tests a crafted target)",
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
			"root"
		],
		"warnings": 1,
		"again": true,
		"dom": "<p>x</p>html",
		"events": [
			"root"
		],
		"ran": [],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<p>x</p>html",
				"evals": 0
			},
			{
				"dom": "<p>x</p>html",
				"evals": 0
			},
			{
				"dom": "<p>x</p>html",
				"evals": 0
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
