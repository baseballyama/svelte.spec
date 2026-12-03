import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable'],
	description: 'The call of hydratable itself throws, so that its caller can catch the exception and the render succeeds, when the value contains a function, a symbol or an instance of another class; it returns for a serializable value (server only: module test that renders with each value)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const results = await module.run();
		assert.equal(results.length, 4);
		const expected = ['<p>returned</p>', '<p>threw</p>', '<p>threw</p>', '<p>threw</p>'];
		results.forEach((body, i) => assert.htmlEqual(body, expected[i], `value ${i}`));
	}
});
