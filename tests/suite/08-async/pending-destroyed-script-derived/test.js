import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.destroyed-work'],
	description: 'A component that is destroyed while its script waits for the first value of an async derived no longer keeps the boundary around it pending (client only: the pending snippet is what the server renders)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true, // the reference keeps the batch of the destroyed component, which nothing completes (sec-annex-f-pending-const-destroyed)
	compileOptions: { experimental: { async: true } },
	async test({ target, assert, flushSync }) {
		const wait = () => new Promise((r) => setTimeout(r, 0));
		const [hide, resolve] = target.querySelectorAll('button');
		await wait();
		assert.equal(target.querySelector('i')?.textContent, 'pending');
		hide.click();
		flushSync();
		await wait();
		resolve.click();
		await wait();
		await wait();
		assert.equal(target.querySelector('i'), null);
		assert.equal(target.querySelector('p')?.textContent, 'done');
	}
});
