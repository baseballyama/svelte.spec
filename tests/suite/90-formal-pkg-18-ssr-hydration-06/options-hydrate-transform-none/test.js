import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "An error of the content of a boundary during hydrate reaches onerror and failed unchanged without transformError; props and context are those of the call",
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
		"transform": null,
		"recover": null,
		"damage": false,
		"sets": []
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
		"after": []
	})
});
