import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.mismatch.trailing', 'hydrate.mismatch.warning', 'api.hydrate.mismatch-recover'],
	description: "When an element follows a component without nodes, before the end marker, hydrate emits hydration_mismatch and mounts the component (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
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
		"warnings": 1,
		"again": true,
		"dom": "",
		"events": [
			"root"
		],
		"ran": [],
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "",
				"evals": 0
			},
			{
				"dom": "",
				"evals": 0
			},
			{
				"dom": "",
				"evals": 0
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
