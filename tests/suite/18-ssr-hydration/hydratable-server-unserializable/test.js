import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable'],
	description: 'A hydratable value containing a function, a symbol or an instance of a class fails the render; a serializable value does not',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		assert.deepEqual(await module.run(), ['ok', 'failed', 'failed', 'failed']);
	}
});
