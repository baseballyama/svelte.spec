import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 26, hydrate only)",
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
			]
		]
	}, {
		"events": [
			[
				"onerror",
				"T:x1"
			]
		],
		"dom": "<b>l</b><p>end</p>",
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
						"l"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<b>l</b><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>N1</b><p>end</p>",
				"read": "N1"
			}
		]
	})
});
