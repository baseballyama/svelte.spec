import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.wait', 'async.batch.independent'],
	description: "The entries that a pending batch writes to a SvelteMap are not shown by an independent later batch, and are shown when the pending batch is committed (client only: about an update)",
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
		assert.equal(p.textContent, '0: a=A 1');
		add.click();
		await tick();
		assert.equal(p.textContent, '0: a=A 1');
		other.click();
		await tick();
		assert.equal(i.textContent, '0');
		assert.equal(p.textContent, '1: a=A 1');
		resolve.click();
		await settle();
		assert.equal(i.textContent, '1');
		assert.equal(p.textContent, '1: a=A2 b=B 2');
	}
});
