import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options', 'api.misuse.legacy-methods'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 23, hydrate only)",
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
		"sets": [],
		"last": [
			"return",
			"$destroy"
		]
	}, {
		"events": [],
		"dom": "<i>l</i><div><b>u</b><u>Q</u><u>u</u></div><div><b>l</b></div><p>end</p>",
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
