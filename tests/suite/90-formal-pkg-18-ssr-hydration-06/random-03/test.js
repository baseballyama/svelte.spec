import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 3, hydrate only)",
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
			],
			[
				"r3",
				"a3",
				"N0"
			]
		]
	}, {
		"events": [
			[
				"failed",
				"T:x5"
			]
		],
		"dom": "<p>l</p><b>l</b><p>l</p><i>c3</i><p>l</p><em>failed T:x5</em><p>end</p>",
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
						"Z"
					]
				]
			},
			{
				"name": "r2",
				"exports": []
			},
			{
				"name": "r3",
				"exports": [
					[
						"a3",
						"c3"
					],
					[
						"b3",
						"Z"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<p>l</p><b>l</b><p>l</p><i>c3</i><p>l</p><em>failed T:x5</em><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<p>N1</p><b>l</b><p>l</p><i>c3</i><p>l</p><em>failed T:x5</em><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<p>N1</p><b>N0</b><p>l</p><i>c3</i><p>l</p><em>failed T:x5</em><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<p>N1</p><b>N0</b><p>l</p><i>c3</i><p>l</p><em>failed T:x5</em><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<p>N1</p><b>N0</b><p>l</p><i>N0</i><p>l</p><em>failed T:x5</em><p>end</p>",
				"read": "N0"
			}
		]
	})
});
