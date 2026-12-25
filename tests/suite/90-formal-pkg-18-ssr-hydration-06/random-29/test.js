import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 29, hydrate only)",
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
		"damage": true,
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
				"r2",
				"b2",
				"N0"
			],
			[
				"r4",
				"a4",
				"N0"
			],
			[
				"r4",
				"b4",
				"N1"
			]
		]
	}, {
		"events": [],
		"dom": "<b>Q</b><u></u><i>v</i><i>u</i><b>u</b><b></b><div><p></p><div><b></b></div></div><p>end</p>",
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
						"u"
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
						"u"
					]
				]
			},
			{
				"name": "r4",
				"exports": [
					[
						"a4",
						""
					],
					[
						"b4",
						""
					]
				]
			}
		],
		"after": [
			{
				"dom": "<b>Q</b><u></u><i>v</i><i>u</i><b>u</b><b></b><div><p></p><div><b></b></div></div><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>Q</b><u></u><i>v</i><i>u</i><b>u</b><b></b><div><p></p><div><b></b></div></div><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<b>Q</b><u></u><i>v</i><i>N0</i><b>N0</b><b></b><div><p></p><div><b></b></div></div><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>Q</b><u></u><i>v</i><i>N0</i><b>N0</b><b>N0</b><div><p>N0</p><div><b></b></div></div><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<b>Q</b><u></u><i>v</i><i>N0</i><b>N0</b><b>N0</b><div><p>N0</p><div><b>N1</b></div></div><p>end</p>",
				"read": "N1"
			}
		]
	})
});
