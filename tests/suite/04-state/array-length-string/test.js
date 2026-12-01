import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.length-coercion"],
	description: "Assigning length on an array state proxy converts the value as for an ordinary array: '0' truncates to length 0, 1.5 throws a RangeError (proposed expected failure of the reference implementation; client only)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [0, false, '[]', true, 3, 3]);
	}
});
