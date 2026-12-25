import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.microtask', 'effect.pre.immediate'],
	description: 'Between a write and the microtask flush, a $effect.pre that is created has its first run at once, but the effects that the write affects do not run, the DOM is not updated and a new $effect waits for the flush (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, ['new pre 1', 'end 0']);
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, ['new pre 1', 'end 0', 'existing 1', 'new user 1']);
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
