import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 27, mount only)",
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
				"r2",
				"a2",
				"N0"
			]
		]
	}, {
		"events": [],
		"dom": "<i>P</i><div><i>Z</i><div><b>l</b><i>u</i><div><b>u</b></div><u>u</u></div></div><p>u</p><i>v</i><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"l"
					]
				]
			},
			{
				"name": "r2",
				"exports": [
					[
						"a2",
						"l"
					]
				]
			},
			{
				"name": "r3",
				"exports": [
					[
						"a3",
						"v"
					],
					[
						"b3",
						"l"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<i>P</i><div><i>Z</i><div><b>N0</b><i>u</i><div><b>u</b></div><u>u</u></div></div><p>u</p><i>v</i><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<i>P</i><div><i>Z</i><div><b>N0</b><i>u</i><div><b>u</b></div><u>u</u></div></div><p>u</p><i>v</i><p>end</p>",
				"read": "N0"
			}
		]
	})
});
