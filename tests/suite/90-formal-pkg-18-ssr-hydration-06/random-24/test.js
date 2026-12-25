import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 24, mount only)",
	kind: 'runtime',
	modes: ['client'],
	props: { "p": "P", "q": "Q" },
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
		"transform": "fulfilled",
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
		"dom": "<i>Q</i><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"Q"
					],
					[
						"b0",
						"outer"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<i>Q</i><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>Q</i><p>end</p>",
				"read": "N1"
			}
		]
	})
});
