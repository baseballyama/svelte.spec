import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.lazy"],
	description: "A derived class field is evaluated at its first read, not when the instance is constructed; on the server a field that is never read is not evaluated",
	kind: 'runtime',
	test({ assert, target, logs }) {
		assert.deepEqual(logs, ['constructed']);
		target.querySelector('button').click();
		assert.deepEqual(logs, ['constructed', 'compute', 2]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['constructed']);
	}
});
