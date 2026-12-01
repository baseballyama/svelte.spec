import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.inert"],
	description: "Reading a derived after the effect that created it was destroyed returns its last value and emits derived_inert",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeWarnings: ['derived_inert'],
	test({ assert, target, logs }) {
		const [read, destroy] = target.querySelectorAll('button');
		read.click();
		destroy.click();
		read.click();
		assert.deepEqual(logs, [2, 2]);
	}
});
