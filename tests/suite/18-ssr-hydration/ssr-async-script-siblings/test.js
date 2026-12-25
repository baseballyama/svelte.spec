import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.error-rejects', 'async.ssr.script'],
	description: 'An asynchronous render waits for the instance script of every component: the rejection of the script of a component rejects the render, also when the script of a later sibling component has settled before it and nothing in the template of the first depends on it (production mode)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		assert.match(await module.run(), /^slow failed/);
	}
});
