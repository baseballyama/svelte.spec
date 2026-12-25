import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.legacy-methods'],
	description: "In development mode, the object that hydrate returns and the one of bind:this have $set, $on and $destroy, which throw component_api_changed (return.$destroy last)",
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
		"transform": null,
		"recover": null,
		"damage": false,
		"sets": [
			[
				"return",
				"n",
				"N1"
			],
			[
				"child",
				"m",
				"M1"
			],
			[
				"return",
				"n",
				"N2"
			]
		],
		"last": [
			"return",
			"$destroy"
		]
	}, {
		"events": [
			[
				"onerror",
				"boom"
			],
			[
				"failed",
				"boom"
			]
		],
		"dom": "<p>P</p><b>Q</b><i>P</i><u>Q</u><em>failed boom</em><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"n",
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
				"name": "child",
				"exports": [
					[
						"m",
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
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>Q</u><em>failed boom</em><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>M1</u><em>failed boom</em><p>end</p>",
				"read": "M1"
			},
			{
				"dom": "<p>N2</p><b>Q</b><i>N2</i><u>M1</u><em>failed boom</em><p>end</p>",
				"read": "N2"
			}
		]
	})
});
