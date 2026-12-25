import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 8, hydrate only)",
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
			]
		]
	}, {
		"events": [],
		"dom": "<i>outer</i><p>l</p><p>v</p><div><i>l</i><div><b>l</b><div><i>l</i><u>l</u></div></div></div><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"Q"
					]
				]
			},
			{
				"name": "r1",
				"exports": []
			}
		],
		"after": [
			{
				"dom": "<i>outer</i><p>l</p><p>v</p><div><i>l</i><div><b>l</b><div><i>l</i><u>l</u></div></div></div><p>end</p>",
				"read": "N0"
			}
		]
	})
});
