import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable-promise'],
	description: 'A value that is not serializable as the fulfillment value of a promise in a hydratable value does not make hydratable throw, and fails the render with hydratable_serialization_failed',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	runtimeError: 'hydratable_serialization_failed',
	testServer() {}
});
