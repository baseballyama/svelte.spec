import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new', 'api.hydrate.options'],
	description: "component_api_invalid_new is an error that a boundary takes and transformError gets (hydrate)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	level: 'diagnostic',
	runtimeError: 'component_api_changed',
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "hydrate",
		"props": {},
		"context": null,
		"transform": "value",
		"recover": null,
		"damage": false,
		"sets": [],
		"last": [
			"return",
			"$set"
		]
	}, {
		"events": [
			[
				"onerror",
				"T:code component_api_invalid_new"
			],
			[
				"failed",
				"T:code component_api_invalid_new"
			]
		],
		"dom": "<em>T:code component_api_invalid_new</em>",
		"objects": [
			{
				"name": "return",
				"exports": [],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			}
		],
		"after": []
	})
});
