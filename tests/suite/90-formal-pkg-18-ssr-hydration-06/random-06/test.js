import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 6, hydrate only)",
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
		"context": null,
		"transform": null,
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
		"events": [],
		"dom": "<i>w</i><b>l</b><u>l</u><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"l"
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
			},
			{
				"name": "r1",
				"exports": [],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			}
		],
		"after": [
			{
				"dom": "<i>w</i><b>l</b><u>N0</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>w</i><b>l</b><u>N0</u><p>end</p>",
				"read": "N1"
			}
		]
	})
});
