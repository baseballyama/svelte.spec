import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "An error that a boundary took in an attempt that ends with a hydration mismatch does not reach transformError and onerror: the component is mounted without an error (hydrate only)",
	kind: 'runtime',
	modes: ['hydrate'],
	props: { "p": "P", "q": "Q" },
	runtimeWarnings: ['hydration_mismatch'],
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
		"damage": true,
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
		"events": [],
		"dom": "<p>P</p><b>Q</b><i>P</i><u>Q</u><u>Z</u><p>end</p>",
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
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>Q</u><u>Z</u><p>end</p>",
				"read": "N1"
			},
			{
				"dom": "<p>N1</p><b>Q</b><i>N1</i><u>M1</u><u>Z</u><p>end</p>",
				"read": "M1"
			},
			{
				"dom": "<p>N2</p><b>Q</b><i>N2</i><u>M1</u><u>Z</u><p>end</p>",
				"read": "N2"
			}
		]
	})
});
