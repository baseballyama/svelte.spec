import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.outside', 'lifecycle.ondestroy.server', 'ssr.render.ondestroy-throw-failed', 'sec-rendercomponent'],
	description: 'onDestroy callbacks of a server render run without a component context: getContext throws in them, in a render that succeeds and in one that fails',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert, logs }) {
		assert.deepEqual(await module.run(), ['ok', 'ok', 'failed', 'failed']);
		assert.deepEqual(logs, ['threw', 'threw', 'threw', 'threw']);
	}
});
