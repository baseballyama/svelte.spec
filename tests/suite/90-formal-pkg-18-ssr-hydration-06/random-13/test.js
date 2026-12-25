import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: "Random components with exports, contexts, bind:this and boundaries behave as the model says (seed 13, mount only)",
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
				"onerror",
				"T:x2"
			]
		],
		"dom": "<i>P</i><u>l</u><b>l</b><div><i>l</i></div><p>end</p>",
		"objects": [
			{
				"name": "return",
				"exports": []
			}
		],
		"after": []
	})
});
