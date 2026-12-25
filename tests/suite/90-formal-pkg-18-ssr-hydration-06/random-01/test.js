import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 1, hydrate only)",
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
				"r1",
				"b1",
				"N0"
			],
			[
				"r2",
				"a2",
				"N0"
			],
			[
				"r2",
				"b2",
				"N1"
			]
		]
	}, {
		"events": [],
		"dom": "<i>v</i><b>w</b><b>l</b><u>w</u><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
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
						"outer"
					]
				]
			},
			{
				"name": "r2",
				"exports": [
					[
						"a2",
						"l"
					],
					[
						"b2",
						"l"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<i>v</i><b>w</b><b>l</b><u>w</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>v</i><b>w</b><b>l</b><u>w</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>v</i><b>w</b><b>l</b><u>w</u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>v</i><b>w</b><b>N1</b><u>w</u><p>end</p>",
				"read": "N1"
			}
		]
	})
});
