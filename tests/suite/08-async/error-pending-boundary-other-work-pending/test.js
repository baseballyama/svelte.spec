import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'A rejection of work that a pending boundary waits for is handled at the latest when its other work has settled, and the content is never shown; whether it is handled before that is implementation-defined and not asserted (client only: the server renders the pending snippet)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		const settle = async () => {
			for (let i = 0; i < 10; i++) await tick();
		};
		const pending = globalThis.__error_pending_boundary;
		await settle();
		assert.htmlEqual(target.innerHTML, '<p>loading</p><p>loading</p>');

		pending.a.reject(new Error('a'));
		pending.c.reject(new Error('c'));
		await settle();
		assert.equal(target.querySelector('i'), null);

		pending.b.resolve('b');
		pending.d.resolve('d');
		await settle();
		assert.htmlEqual(target.innerHTML, '<p>failed a</p><p>failed c</p>');
		delete globalThis.__error_pending_boundary;
	}
});
