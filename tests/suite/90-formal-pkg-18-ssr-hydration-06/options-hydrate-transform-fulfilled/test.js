import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "An error of the content of a boundary during hydrate reaches onerror and failed as the fulfillment value of the promise of transformError; props and context are those of the call",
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
		"sets": []
	}, {
		"events": [
			[
				"onerror",
				"T:boom"
			],
			[
				"failed",
				"T:boom"
			]
		],
		"dom": "<p>P</p><b>Q</b><i>P</i><u>Q</u><em>failed T:boom</em><p>end</p>",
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
