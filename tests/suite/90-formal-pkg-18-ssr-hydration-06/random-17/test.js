import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 17, hydrate only)",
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
			],
			[
				"r2",
				"a2",
				"N0"
			]
		],
		"last": [
			"return",
			"$destroy"
		]
	}, {
		"events": [],
		"dom": "<b>l</b><u>c0</u><p></p><u>c0</u><div><p>u</p><u>w</u></div><i>l</i><p>l</p><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"c0"
					],
					[
						"b0",
						"l"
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
				"exports": [
					[
						"a1",
						""
					]
				],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			},
			{
				"name": "r2",
				"exports": [
					[
						"a2",
						"l"
					]
				],
				"calls": [
					"component_api_changed",
					"component_api_changed",
					"component_api_changed"
				]
			},
			{
				"name": "r3",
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
				"dom": "<b>l</b><u>N0</u><p></p><u>c0</u><div><p>u</p><u>w</u></div><i>l</i><p>l</p><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>N1</b><u>N0</u><p></p><u>c0</u><div><p>u</p><u>w</u></div><i>l</i><p>l</p><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<b>N1</b><u>N0</u><p></p><u>c0</u><div><p>u</p><u>w</u></div><i>N0</i><p>l</p><p>end</p>",
				"read": "N0"
			}
		]
	})
});
