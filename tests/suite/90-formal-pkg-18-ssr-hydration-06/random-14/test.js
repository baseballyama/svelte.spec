import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 14, hydrate only)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { "p": "P", "q": "Q" },
	runtimeError: 'component_api_changed',
	runtimeWarnings: ['hydration_mismatch'],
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
		"damage": true,
		"sets": [
			[
				"return",
				"a0",
				"N0"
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
				"T:x2"
			],
			[
				"failed",
				"T:x2"
			]
		],
		"dom": "<i>P</i><b>l</b><div><p>u</p><u>u</u><em>failed T:x2</em></div><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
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
				"dom": "<i>P</i><b>l</b><div><p>u</p><u>u</u><em>failed T:x2</em></div><p>end</p>",
				"read": "N0"
			}
		]
	})
});
