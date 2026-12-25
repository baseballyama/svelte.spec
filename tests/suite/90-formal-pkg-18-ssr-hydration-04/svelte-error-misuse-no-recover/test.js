import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.svelte-error'],
	description: "A Svelte runtime error during hydration is thrown by hydrate with recover: false too, and the component is not instantiated again (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'state_descriptors_fixed',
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
			"code": "state_descriptors_fixed"
		},
		"log": [
			"root",
			"child",
			"misuse"
		],
		"warnings": 0,
		"again": false
	})
});
