import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable'],
	description: 'hydratable throws when it is called with a value that is not serializable, so the exception can be caught by the caller or by an error boundary and the render succeeds (a symbol and an instance of another class nested in an array, caught by the caller; a function, caught by a boundary)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert, logs }) {
		const body = await module.run();
		assert.htmlEqual(body, '<p>failed T</p>');
		assert.deepEqual(logs, ['threw', 'threw']);
	}
});
