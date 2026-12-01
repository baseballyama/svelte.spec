import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.throw'],
	description: 'An exception thrown while rendering propagates from the synchronous read and rejects the awaited render result',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const a = module.sync();
		assert.ok(a instanceof Error);
		assert.equal(a.message, 'boom');
		const b = await module.awaited();
		assert.ok(b instanceof Error);
		assert.equal(b.message, 'boom');
	}
});
