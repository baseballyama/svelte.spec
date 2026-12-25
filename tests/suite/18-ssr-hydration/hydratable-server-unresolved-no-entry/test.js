import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unresolved', 'api.hydratable.server.unserializable'],
	description: 'A call of hydratable that throws because its value is not serializable adds no entry, so a pending promise in that value causes no unresolved_hydratable',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>x</p>',
	runtimeWarnings: [],
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['threw']);
	}
});
