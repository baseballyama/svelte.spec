import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception-no-recover'],
	description: "When a component in a block throws during hydration, hydrate with recover: false throws hydration_failed and does not instantiate the component again (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'hydration_failed',
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"recover": false,
		"pre": "",
		"post": "",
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
		"error": {
			"code": "hydration_failed"
		},
		"log": [
			"root",
			"child",
			"boom"
		],
		"warnings": 0,
		"again": false
	})
});
