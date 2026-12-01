import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable'],
	description: 'hydratable throws when it is called with a value that is not serializable, so the exception can be caught by the caller or by an error boundary and the render succeeds; a value that is not serializable inside a promise fails the render with hydratable_serialization_failed',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert, logs }) {
		const body = await module.run();
		assert.htmlEqual(body, '<p>failed T</p>');
		assert.deepEqual(logs, ['threw']);
	}
});
