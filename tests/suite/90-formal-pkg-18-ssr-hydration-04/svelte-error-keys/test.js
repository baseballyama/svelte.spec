import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.svelte-error'],
	description: "A Svelte runtime error during hydration is thrown by hydrate, and the component is not instantiated again (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_duplicate',
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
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
			"code": "each_key_duplicate"
		},
		"log": [
			"root",
			"child"
		],
		"warnings": 0,
		"again": false
	})
});
