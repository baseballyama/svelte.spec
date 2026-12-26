import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.abort-signal', 'async.script.context-restored'],
	description: 'During server rendering, getAbortSignal() called in the rest of the statement that contains a top-level await returns the signal of the render, which is aborted when the render has finished',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		const { body, found } = await module.run();
		assert.htmlEqual(body, '<p>false</p>');
		assert.equal(found[0], found[1]);
		assert.equal(found[1].aborted, true);
	}
});
