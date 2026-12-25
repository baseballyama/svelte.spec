import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.error-rejects', 'api.hydratable.server.clobbering', 'api.hydratable.server.rejected'],
	description: 'When the content of a render fails, the render fails with the exception of the content, also when an entry of its hydratable table contains a rejected promise and a later call with the same key gave another value (module test: the exception of the user is inspected)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { dev: true, experimental: { async: true } },
	async testServer({ module, assert }) {
		assert.match(await module.run(), /^content failed/);
	}
});
