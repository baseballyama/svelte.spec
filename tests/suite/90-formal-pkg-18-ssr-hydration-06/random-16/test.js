import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 16, hydrate only)",
	kind: 'runtime',
	modes: ['hydrate'],
	props: { "p": "P", "q": "Q" },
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
			]
		]
	}, {
		"events": [],
		"dom": "<p>P</p><div><p>v</p></div><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"l"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<p>P</p><div><p>v</p></div><p>end</p>",
				"read": "N0"
			}
		]
	})
});
