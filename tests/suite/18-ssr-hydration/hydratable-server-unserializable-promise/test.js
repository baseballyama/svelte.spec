import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable-promise'],
	description: 'A value that is not serializable as the fulfillment value of a promise in a hydratable value does not make hydratable throw (a try/catch around the call and an error boundary around a child that makes such a call catch nothing), and the render fails with hydratable_serialization_failed',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'hydratable_serialization_failed',
	async testServer({ module, assert, logs }) {
		try {
			await module.run();
		} finally {
			assert.deepEqual(logs, ['returned', 'child returned']);
		}
	}
});
