import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new'],
	description: "With compatibility.componentApi 4, new C() does not throw component_api_invalid_new in development mode",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, compatibility: { componentApi: 4 } },
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "mount",
		"props": {},
		"context": null,
		"transform": null,
		"recover": null,
		"damage": false,
		"sets": []
	}, {
		"events": [],
		"dom": "<p>after</p>",
		"objects": [
			{
				"name": "return",
				"exports": []
			}
		],
		"after": []
	})
});
