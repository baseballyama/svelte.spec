import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count'],
	description: "$effect.pending() counts one pending run for a const tag whose initializer awaits, whether or not the content reads the constant (client only: about an update)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert }) {
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		await settle();
		const [change, resolve] = target.querySelectorAll('button');
		const [span] = target.querySelectorAll('span');
		assert.equal(span.textContent, '0');
		change.click();
		await settle();
		assert.equal(span.textContent, '1');
		resolve.click();
		await settle();
		assert.equal(span.textContent, '0');
		assert.equal(target.querySelector('h2').textContent, '1');
	}
});
