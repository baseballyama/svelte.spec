import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.value', 'sec-inspect-rune-syntax'],
	description: 'In $inspect(x).foo(), only $inspect(x) is a rune call; its value is undefined, so calling .foo() on it throws a TypeError (development mode)',
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ assert, logs }) {
		assert.deepEqual(logs.filter((l) => typeof l === 'boolean' || l === 'no error'), [true]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs.filter((l) => typeof l === 'boolean' || l === 'no error'), [true]);
	}
});
