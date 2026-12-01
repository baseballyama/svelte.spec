import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "state_unsafe_mutation is also thrown when the write happens in a function called by the derived, and when the derived is read outside any effect",
	kind: 'runtime',
	modes: ['client'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true]);
	}
});
