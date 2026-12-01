import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "Assigning to a derived variable during the evaluation of another derived throws state_unsafe_mutation",
	kind: 'runtime',
	modes: ['client'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true]);
	}
});
