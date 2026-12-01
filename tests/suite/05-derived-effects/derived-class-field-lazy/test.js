import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.lazy"],
	description: "A derived class field is evaluated at its first read, not when the instance is constructed",
	kind: 'runtime',
	test({ assert, target, logs }) {
		assert.deepEqual(logs, ['constructed']);
		target.querySelector('button').click();
		assert.deepEqual(logs, ['constructed', 'compute', 2]);
	}
});
