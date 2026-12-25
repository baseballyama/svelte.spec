import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 12, mount only)",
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
				"r5",
				"a5",
				"N0"
			]
		]
	}, {
		"events": [
			[
				"failed",
				"T:x1"
			]
		],
		"dom": "<p>P</p><em>failed T:x1</em><p>u</p><p>u</p><u></u><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"a0",
						"P"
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
						"l"
					]
				]
			},
			{
				"name": "r5",
				"exports": [
					[
						"a5",
						"u"
					],
					[
						"b5",
						"u"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<p>P</p><em>failed T:x1</em><p>u</p><p>u</p><u></u><p>end</p>",
				"read": "N0"
			},
			{
				"dom": "<p>P</p><em>failed T:x1</em><p>u</p><p>N0</p><u></u><p>end</p>",
				"read": "N0"
			}
		]
	})
});
