import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.error-value', 'reactivity.inv.derived-value', 'reactivity.inv.error-containment'],
	description: 'If a derived throws and no error boundary handles it, the exception is its value: reads rethrow it without re-evaluation until a dependency changes',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		inc.click();
		read.click();
		read.click();
		inc.click();
		read.click();
		assert.deepEqual(logs, ['evaluate 1', 'caught odd 1', 'caught odd 1', 'evaluate 2', 'value 2']);
	}
});
