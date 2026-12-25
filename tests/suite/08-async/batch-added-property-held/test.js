import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.wait', 'async.batch.independent'],
	description: "A property that a pending batch adds to a state proxy is not among the keys that an independent later batch shows, and is shown when the pending batch is committed (client only: about an update)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, tick, assert }) {
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		await settle();
		const [i] = target.querySelectorAll('i');
		const [p] = target.querySelectorAll('p');
		const [add, other, resolve] = target.querySelectorAll('button');
		assert.equal(p.textContent, '0: a');
		add.click();
		await tick();
		assert.equal(p.textContent, '0: a');
		other.click();
		await tick();
		assert.equal(i.textContent, '0');
		assert.equal(p.textContent, '1: a');
		resolve.click();
		await settle();
		assert.equal(i.textContent, '1');
		assert.equal(p.textContent, '1: a,b');
	}
});
