import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert'],
	description: 'Reading a derived whose owner was destroyed, with no change of its dependencies since its last evaluation, returns the memoized value without derived_inert',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeWarnings: [],
	test({ assert, target, logs }) {
		const [read, destroy] = target.querySelectorAll('button');
		read.click();
		destroy.click();
		read.click();
		assert.deepEqual(logs, ['eval', 2, 2]);
	}
});
