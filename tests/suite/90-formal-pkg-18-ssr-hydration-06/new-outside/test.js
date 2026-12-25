import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new'],
	description: "In development mode, new C(options) outside any component throws component_api_invalid_new (client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	props: { "p": "P", "q": "Q" },
	runtimeError: 'component_api_invalid_new',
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
		"sets": []
	}, {
		"error": {
			"code": "component_api_invalid_new"
		}
	})
});
