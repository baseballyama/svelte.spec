import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count'],
	description: '$effect.pending() in a pending snippet belongs to the boundary that encloses the boundary of the snippet, so it does not count the work of that boundary (client only: about pending content)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert }) {
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		await settle();
		assert.equal(target.querySelector('i').textContent, '0');
		target.querySelector('button').click();
		await settle();
		assert.equal(target.querySelector('b').textContent, 'a');
	}
});
