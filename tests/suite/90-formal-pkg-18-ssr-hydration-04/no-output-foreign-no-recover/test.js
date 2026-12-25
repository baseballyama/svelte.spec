import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.no-output-no-recover'],
	description: "When the target has only HTML that was not produced by server rendering, hydrate with recover: false throws hydration_failed and does not instantiate the component (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'hydration_failed',
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"recover": false,
		"pre": "text<!--note--><p>old</p>",
		"post": "",
		"target": "none",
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
