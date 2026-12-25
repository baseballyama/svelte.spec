import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-no-recover', 'hydrate.mismatch.warning'],
	description: "When an element is where the marker of a block must be, inside an error boundary, which does not handle a mismatch, hydrate with recover: false emits hydration_mismatch and throws hydration_failed (hydrate only: tests a crafted target)",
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
		"trailing": "",
		"insert": [
			"dfn",
			"<del></del>"
		],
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
