import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.error-failed'],
	description: 'A boundary whose content rejects is rendered as its failed snippet although other async work of the content settles only later; whether the render waits for that work is not asserted',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		assert.htmlEqual(await module.run(), '<p>failed x</p>');
	}
});
