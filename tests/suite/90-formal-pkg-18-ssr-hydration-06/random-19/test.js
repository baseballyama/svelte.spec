import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 19, mount only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	props: { "p": "P", "q": "Q" },
	runtimeError: 'component_api_changed',
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "mount",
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
		"events": [],
		"dom": "<b>Q</b><u>w</u><p>end</p>",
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
						"Q"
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
				"dom": "<b>Q</b><u>w</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>N1</b><u>w</u><p>end</p>",
				"read": "N1"
			}
		]
	})
});
