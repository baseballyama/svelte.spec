import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-invalid', 'svelte-boundary.server.failed'],
	description: 'The await_invalid error of a synchronous render is an exception of the content that reaches the async expression: a boundary with a failed snippet handles it when transformError is given, and otherwise it propagates out of render',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'await_invalid',

	testServer({ assert, module }) {
		const { body, seen } = module.with_transform();
		assert.htmlEqual(body, '<p>failed T</p>');
		assert.equal(seen.length, 1);
		module.without_transform();
	}
});
