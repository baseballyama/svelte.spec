import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.clobbering', 'api.hydratable.server.rejected'],
	description: 'When the value of a later call with the same key contains a promise that is rejected, the render fails with hydratable_serialization_failed, and not with the hydratable_clobbering of a comparison that was started after it',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_serialization_failed'
});
