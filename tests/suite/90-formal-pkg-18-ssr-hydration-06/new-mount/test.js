import { defineTest } from '#harness';
import { runHydrate } from '../_lib/run.js';

export default defineTest({
	spec: ['api.misuse.new'],
	description: "In development mode, new C() in an instance script throws component_api_invalid_new out of mount",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_invalid_new',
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
		"error": {
			"code": "component_api_invalid_new"
		}
	})
});
