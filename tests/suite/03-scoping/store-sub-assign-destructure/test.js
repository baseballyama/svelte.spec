import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.assign-pattern'],
	description: 'A destructuring assignment calls set for every store subscription in the pattern, in order, and evaluates to the right-hand side',
	kind: 'runtime',
	html: '<p>9 2 {"y":6}</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['a', 'set', '1'],
			['b', 'set', '2'],
			['result', '[1,2]'],
			['a', 'set', '5'],
			['c', 'set', '{"y":6}'],
			['a', 'set', '9']
		]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [
			['a', 'set', '1'],
			['b', 'set', '2'],
			['result', '[1,2]'],
			['a', 'set', '5'],
			['c', 'set', '{"y":6}'],
			['a', 'set', '9']
		]);
	}
});
