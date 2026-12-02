import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.throw'],
	description: 'An exception thrown by a template expression of a child component inside if and each blocks propagates unchanged (the same object) from a synchronous read of html or head and rejects the awaited render result; a thrown value that is not an Error propagates too',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const out = await module.run();
		assert.equal(out.sync, out.error);
		assert.equal(out.awaited, out.error);
		assert.equal(out.string, 'plain string');
		assert.htmlEqual(out.ok, '<p>before</p><span>fine</span>');
	}
});
