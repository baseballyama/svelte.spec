import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override"],
	description: "Assigning to a derived notifies its dependents",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		const [assign, same] = target.querySelectorAll('button');
		assign.click();
		flushSync();
		same.click();
		flushSync();
		assert.deepEqual(logs, [['effect', 0], ['effect', 5]]);
	}
});
