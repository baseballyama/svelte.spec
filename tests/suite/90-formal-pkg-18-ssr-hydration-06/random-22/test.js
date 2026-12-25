import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 22, hydrate only)",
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
		"transform": "value",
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
		"events": [
			[
				"onerror",
				"T:x1"
			],
			[
				"onerror",
				"T:x3"
			],
			[
				"failed",
				"T:x3"
			],
			[
				"failed",
				"T:x5"
			]
		],
		"dom": "<i>l</i><i>c2</i><em>failed T:x3</em><div><i>Z</i><em>failed T:x5</em></div><p>end</p>",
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
				"dom": "<i>N0</i><i>c2</i><em>failed T:x3</em><div><i>Z</i><em>failed T:x5</em></div><p>end</p>",
				"read": "N0"
			}
		]
	})
});
