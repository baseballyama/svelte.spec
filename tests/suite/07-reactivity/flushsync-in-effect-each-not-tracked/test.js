import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.get.tracks'],
	description: 'State that an each block reads while a flushSync() called by an effect updates it does not become a dependency of that effect: a later change of the list updates the list and does not run the effect (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [go, add] = target.querySelectorAll('button');
		const list = () => [...target.querySelectorAll('p')].map((p) => p.textContent).join();
		assert.deepEqual(logs.splice(0), ['effect ran']);
		flushSync(() => go.click());
		assert.equal(list(), '1,2');
		assert.deepEqual(logs.splice(0), ['effect ran']);
		flushSync(() => add.click());
		assert.equal(list(), '1,2,3');
		assert.deepEqual(logs, []);
	}
});
