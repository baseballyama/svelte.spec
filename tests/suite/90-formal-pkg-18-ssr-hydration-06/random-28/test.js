import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 28, hydrate only)",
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
				"return",
				"a0",
				"N0"
			],
			[
				"return",
				"b0",
				"N1"
			]
		],
		"last": [
			"return",
			"$set"
		]
	}, {
		"events": [
			[
				"onerror",
				"T:x1"
			]
		],
		"dom": "<b>v</b><u>Q</u><u></u><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						""
					],
					[
						"b0",
						"P"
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
				"dom": "<b>v</b><u>Q</u><u>N0</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>v</b><u>Q</u><u>N0</u><p>end</p>",
				"read": "N1"
			}
		]
	})
});
