import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.render.ondestroy-before-abort'],
	description: 'When a render succeeds, the onDestroy callbacks run before the abort signal of the render is aborted, for a synchronous and an awaited render',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert, logs }) {
		await module.run();
		assert.deepEqual(logs, ['sync', 'destroy aborted=false', 'await', 'destroy aborted=false']);
	}
});
