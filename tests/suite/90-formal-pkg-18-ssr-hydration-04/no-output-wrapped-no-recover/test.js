import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.no-output-no-recover'],
	description: "When the target has the server output only inside another element, hydrate with recover: false throws hydration_failed and does not instantiate the component (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'hydration_failed',
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"recover": false,
		"pre": "",
		"post": "",
		"target": "wrapped",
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
		"error": {
			"code": "hydration_failed"
		},
		"log": [],
		"warnings": 0,
		"again": false
	})
});
