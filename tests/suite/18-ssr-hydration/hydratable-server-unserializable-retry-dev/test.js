import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable', 'api.hydratable.server.clobbering'],
	description: 'In development mode, a call of hydratable that throws because its value is not serializable adds no entry: a later call with the same key calls its fn, returns its value, and the render does not fail with hydratable_clobbering (there is no earlier entry to compare with)',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	html: '<p>2</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['fn1', 'threw', 'fn2']);
	}
});
