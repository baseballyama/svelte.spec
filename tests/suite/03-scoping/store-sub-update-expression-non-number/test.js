import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.update-expression'],
	description: 'Update expressions on a store subscription apply ToNumeric to the current value, as ECMA-262 does: strings become Numbers and BigInts stay BigInts',
	kind: 'runtime',
	html: '<p>2 4 2</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['s', 'set', '2'],
			['t', 'set', '4'],
			['b', 'set', 2n],
			['number', 1, 'number', 4, 'bigint', 1n]
		]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [
			['s', 'set', '2'],
			['t', 'set', '4'],
			['b', 'set', 2n],
			['number', 1, 'number', 4, 'bigint', 1n]
		]);
	}
});
