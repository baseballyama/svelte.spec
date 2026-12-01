import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.equality'],
	description: 'A derived re-evaluated from +0 to -0 is not changed: deriveds and effects that depend on it are not re-run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [inc] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, [['read', '0'], 'effect']);
	}
});
