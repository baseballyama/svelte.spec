import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "An error during hydration of a boundary that has only a failed snippet is passed to transformError, and its result reaches the snippet (hydrate only)",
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
		"sets": []
	}, {
		"events": [
			[
				"failed",
				"T:boom"
			]
		],
		"dom": "<p>P</p><b>Q</b><i>P</i><u>Q</u><em>T:boom</em><p>end</p>",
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
		"after": []
	})
});
