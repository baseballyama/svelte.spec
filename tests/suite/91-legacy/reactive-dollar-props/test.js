import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dollar-props'],
	description: 'A reactive statement that references $$props runs again when any prop changes',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.deepEqual(logs, [['props', 1], ['props', 2], ['props', 2]]);
	}
});
