import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new'],
	description: "With compatibility.componentApi 4, new C(options) outside any component mounts C in development mode (client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, compatibility: { componentApi: 4 } },
	props: { "p": "P", "q": "Q" },
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "new",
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
				"n",
				"N1"
			],
			[
				"child",
				"m",
				"M1"
			],
			[
				"return",
				"n",
				"N2"
			]
		]
	}, {
		"events": [
			[
				"onerror",
				"boom"
			],
			[
				"failed",
				"boom"
			]
		],
		"dom": "<p>P</p><b>Q</b><i>P</i><u>Q</u><em>failed boom</em><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": [
					[
						"n",
						"P"
					]
				]
			},
			{
				"name": "child",
				"exports": [
					[
						"m",
						"Q"
					]
				]
			}
		],
		"after": [
			{
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>Q</u><em>failed boom</em><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>M1</u><em>failed boom</em><p>end</p>",
				"read": "M1"
			},
			{
				"dom": "<p>N2</p><b>Q</b><i>N2</i><u>M1</u><em>failed boom</em><p>end</p>",
				"read": "N2"
			}
		]
	})
});
