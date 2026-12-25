import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.returns', 'api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 2, hydrate only)",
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
				"T:x2"
			]
		],
		"dom": "<p>outer</p><div><i>P</i><em>failed T:x2</em></div><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": []
			}
		],
		"after": []
	})
});
