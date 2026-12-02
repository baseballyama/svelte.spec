import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.order', 'async.ssr.await-render'],
	description: 'During asynchronous server rendering, onDestroy callbacks run in the order of the rendered tree (children before parents, siblings in document order), regardless of awaits in between',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		const { body, destroyed } = await module.run();
		assert.htmlEqual(body, '<div>A</div><div>B</div>');
		assert.deepEqual(destroyed, ['C', 'A', 'B', 'B*', 'root']);
	}
});
