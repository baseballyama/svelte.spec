import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 5, hydrate only)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { "p": "P", "q": "Q" },
	runtimeError: 'component_api_changed',
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "hydrate",
		"props": {
			"p": "P",
			"q": "Q"
		},
		"context": [
			[
				"z",
				"Z"
			],
			[
				"k",
				"outer"
			]
		],
		"transform": "value",
		"recover": null,
		"damage": false,
		"sets": [
			[
				"r1",
				"a1",
				"N0"
			]
		],
		"last": [
			"return",
			"$set"
		]
	}, {
		"events": [],
		"dom": "<p>l</p><u>v</u><u></u><b>l</b><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			},
			{
				"name": "r1",
				"exports": [
					[
						"a1",
						"l"
					]
				],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			}
		],
		"after": [
			{
				"dom": "<p>l</p><u>v</u><u></u><b>N0</b><p>end</p>",
				"read": "N0"
			}
		]
	})
});
