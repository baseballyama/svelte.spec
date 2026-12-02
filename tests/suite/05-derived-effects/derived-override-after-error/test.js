import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.error"],
	description: "Assigning a value to a derived that holds an error replaces the error, even when the assigned value is equal to the thrown value; a later change of a dependency re-evaluates the derived (ported from runtime-runes/writable-derived-assign-after-error and writable-derived-assign-same-value-after-error)",
	kind: "runtime",
	test({ assert, target, logs }) {
		const [increment, assign, same] = target.querySelectorAll('button');
		increment.click();
		assert.deepEqual(logs, ['threw error']);
		assign.click();
		assert.deepEqual(logs, ['threw error', 42]);
		increment.click();
		assert.deepEqual(logs, ['threw error', 42, 2]);
		same.click();
		assert.deepEqual(logs, ['threw error', 42, 2, 'threw boom', 'boom']);
	}
});
