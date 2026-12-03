import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.destroyed'],
	description: 'While a component is destroyed (in an effect teardown, while its subscriptions are still active), a store subscription reads the current value of the store, and an assignment to it calls the store set method, so the store itself holds the new value afterwards. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ target, assert, logs, flushSync }) {
		const [hide, get] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.deepEqual(logs, [0, ['set', 1], 1]);
		get.click();
		flushSync();
		assert.deepEqual(logs, [0, ['set', 1], 1, ['get', 1]]);
	}
});
