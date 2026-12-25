import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 9, hydrate only)",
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
		"events": [],
		"dom": "<i>Q</i><div><i>Z</i></div><i>outer</i><i>u</i><b>v</b><u>l</u><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": []
			},
			{
				"name": "r1",
				"exports": []
			},
			{
				"name": "r3",
				"exports": []
			}
		],
		"after": []
	})
});
