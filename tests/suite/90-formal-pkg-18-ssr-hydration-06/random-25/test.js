import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 25, hydrate only)",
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
			],
			[
				"return",
				"b0",
				"N1"
			],
			[
				"r1",
				"a1",
				"N0"
			]
		]
	}, {
		"events": [],
		"dom": "<i>Z</i><b>u</b><p>end</p>",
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
						"outer"
					]
				]
			},
			{
				"name": "r1",
				"exports": [
					[
						"a1",
						"l"
					],
					[
						"b1",
						"Z"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<i>Z</i><b>u</b><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>Z</i><b>u</b><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<i>Z</i><b>u</b><p>end</p>",
				"read": "N0"
			}
		]
	})
});
