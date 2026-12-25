import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-no-recover', 'hydrate.mismatch.warning', 'hydrate.mismatch.trailing'],
	description: "When an element follows the content inside the server output, hydrate with recover: false emits hydration_mismatch and throws hydration_failed (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'hydration_failed',
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"recover": false,
		"pre": "",
		"post": "",
		"target": "output",
		"trailing": "<del>x</del>",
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
		"error": {
			"code": "hydration_failed"
		},
		"log": [
			"root",
			"child"
		],
		"warnings": 1,
		"again": false
	})
});
