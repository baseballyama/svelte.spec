import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.mismatch.warning', 'hydrate.mismatch.trailing'],
	description: "In development mode, a mismatch after an {@html} tag with another value emits hydration_mismatch once, after hydration_html_changed (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_html_changed', 'hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"pre": "",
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
		"warnings": 2,
		"again": true,
		"dom": "<p>client</p><b>a0</b>",
		"events": [],
		"ran": [],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<p>client</p><b>a1</b>",
				"evals": 1
			},
			{
				"dom": "<p>client</p><b>a1</b>",
				"evals": 0
			},
			{
				"dom": "<p>client</p><b>a2</b>",
				"evals": 1
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
