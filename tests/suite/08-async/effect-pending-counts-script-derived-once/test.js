import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count'],
	description: '$effect.pending() counts one pending async derived in the script of a component created by an update once, whether or not its template reads the derived (client only: about an update)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert }) {
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		await settle();
		const [show, resolve] = target.querySelectorAll('button');
		const u = target.querySelector('u');
		assert.equal(u.textContent, '0');
		show.click();
		await settle();
		assert.equal(u.textContent, '1');
		resolve.click();
		await settle();
		assert.equal(u.textContent, '0');
	}
});
