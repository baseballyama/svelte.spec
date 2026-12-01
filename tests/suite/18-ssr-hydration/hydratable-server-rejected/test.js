import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.rejected'],
	description: 'A rejected promise in a hydratable value fails the render with hydratable_serialization_failed',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	runtimeError: 'hydratable_serialization_failed'
});
