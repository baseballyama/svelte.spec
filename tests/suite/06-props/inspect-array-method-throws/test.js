import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.update', 'inspect.array-method'],
	description: 'After a mutating method of a state array threw (here from the comparator of sort), changes of inspected state still call the $inspect callback (no server mode: the test clicks buttons)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [sort, increment] = target.querySelectorAll('button');
		sort.click();
		increment.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0], ['update', 1]]);
	}
});
