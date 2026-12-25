import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new'],
	description: "In development mode, new C() in an instance script throws component_api_invalid_new out of hydrate",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_invalid_new',
	test: (ctx) =>
		runHydrate(ctx, {
		"method": "hydrate",
		"props": {},
		"context": null,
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
