import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.module'],
	description: 'Runes in a .svelte.js module: class state fields, deriveds and an effect root',
	kind: 'runtime',

	test({ module, assert, flushSync, logs }) {
		const counter = new module.Counter();
		const stop = module.watch(counter);
		flushSync();
		assert.deepEqual(logs, ['count is 0']);

		counter.increment();
		assert.equal(counter.doubled, 2);
		flushSync();
		assert.deepEqual(logs, ['count is 0', 'count is 1']);

		stop();
		counter.increment();
		flushSync();
		assert.deepEqual(logs, ['count is 0', 'count is 1']);
	},

	testServer({ module, assert }) {
		const counter = new module.Counter();
		counter.increment();
		assert.equal(counter.doubled, 2);
	}
});
