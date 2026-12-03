import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.throw'],
	description: 'An exception thrown while rendering propagates from the synchronous read and rejects the awaited render result',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		// the same exception object each time (messages are not compared)
		const a = module.sync();
		assert.ok(a !== null && a === globalThis.__ssr18_boom);
		const b = await module.awaited();
		assert.ok(b !== null && b === globalThis.__ssr18_boom);
		assert.notEqual(a, b);
		delete globalThis.__ssr18_boom;
	}
});
