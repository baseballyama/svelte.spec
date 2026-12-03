import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.coalesce', 'reactivity.inv.batching', 'reactivity.set.schedules'],
	description: 'Writes made by several event handlers in the same task (a source and a proxy property) form one batch: nothing is updated until the microtask flush, which runs the effect once with the final values',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		a.click();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0 0');
		assert.deepEqual(logs, ['effect 0 0']);
		await Promise.resolve();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 1');
		assert.deepEqual(logs, ['effect 0 0', 'effect 2 1']);
	}
});
