import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.render.ondestroy-throw', 'ssr.render.ondestroy-throw-failed'],
	description: 'In async mode, when onDestroy callbacks throw after a successful render, every callback still runs and the awaited render result is rejected with the first exception; when the render itself failed, it is rejected with that exception',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert, logs }) {
		assert.deepEqual(await module.run(), ['destroy#0', 'render']);
		assert.deepEqual(logs, ['destroy 0', 'destroy 1', 'destroy 2', 'destroy 0', 'destroy 1']);
	}
});
