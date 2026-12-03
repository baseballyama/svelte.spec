import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.value', 'sec-inspect-rune-syntax'],
	description: 'In $inspect(x).foo(), only $inspect(x) is a rune call; its value is undefined also in production mode, so the program compiles to valid code and calling .foo() on it throws a TypeError',
	kind: 'runtime',

	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
