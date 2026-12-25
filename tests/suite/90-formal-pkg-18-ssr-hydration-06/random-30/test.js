import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 30, hydrate only)",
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
			],
			[
				"r1",
				"b1",
				"N1"
			]
		]
	}, {
		"events": [],
		"dom": "<b>Q</b><div><b></b><u></u><i>l</i></div><p>end</p>",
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
						"l"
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
						"l"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<b>N0</b><div><b></b><u></u><i>l</i></div><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>N0</b><div><b></b><u></u><i>l</i></div><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<b>N0</b><div><b></b><u></u><i>N0</i></div><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>N0</b><div><b></b><u></u><i>N0</i></div><p>end</p>",
				"read": "N1"
			}
		]
	})
});
