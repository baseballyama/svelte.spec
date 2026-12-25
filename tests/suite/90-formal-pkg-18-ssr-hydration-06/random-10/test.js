import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 10, hydrate only)",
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
			"$on"
		]
	}, {
		"events": [
			[
				"onerror",
				"x2"
			],
			[
				"failed",
				"x2"
			],
			[
				"failed",
				"x4"
			]
		],
		"dom": "<p>u</p><b>v</b><em>failed x2</em><i>Z</i><em>failed x4</em><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"Z"
					],
					[
						"b0",
						"u"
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
				"exports": [
					[
						"a3",
						"Z"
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
				"dom": "<p>u</p><b>v</b><em>failed x2</em><i>Z</i><em>failed x4</em><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<p>u</p><b>v</b><em>failed x2</em><i>Z</i><em>failed x4</em><p>end</p>",
				"read": "N1"
			}
		]
	})
});
