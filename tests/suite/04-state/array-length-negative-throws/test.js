import { defineTest } from '#harness';

const expected = [
	[true, 3, '[1,2,3]'],
	[true, 3, '[1,2,3]']
];

export default defineTest({
	spec: ['state.array.length-coercion'],
	description:
		'Assigning -1 or NaN to the length of an array state proxy throws a RangeError and changes nothing, as for an ordinary array (ToUint32 of the value differs from ToNumber of it)',
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), expected);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), expected);
	}
});
