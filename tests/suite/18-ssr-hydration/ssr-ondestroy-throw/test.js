import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.render.ondestroy-throw', 'ssr.render.ondestroy-throw-failed'],
	description: 'When onDestroy callbacks throw after a successful server render, every callback still runs and the render fails with the first exception (destroy#0, the exception of the second callback, compared by identity); when the render itself failed, it fails with its own exception; for a synchronous read and for an awaited render result',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert, logs }) {
		assert.deepEqual(await module.run(), ['destroy#0', 'destroy#0', 'render', 'render']);
		const ok = ['destroy 0', 'destroy 1', 'destroy 2'];
		const failed = ['destroy 0', 'destroy 1'];
		assert.deepEqual(logs, [...ok, ...ok, ...failed, ...failed]);
	}
});
