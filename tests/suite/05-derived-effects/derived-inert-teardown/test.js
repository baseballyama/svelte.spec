import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert', 'derived.inert.teardown'],
	description: 'A derived whose owner was destroyed is evaluated normally when it is read while a teardown function runs; other reads after a dependency change emit derived_inert',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeWarnings: ['derived_inert'],
	test({ assert, target, logs, flushSync }) {
		const [hide, inc, read, destroy] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		read.click();
		destroy.click();
		assert.deepEqual(logs, ['read 0', 'teardown 10']);
	}
});
