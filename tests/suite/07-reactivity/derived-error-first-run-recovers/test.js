import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.error-value', 'reactivity.inv.error-containment'],
	description: 'A derived that throws on its first evaluation keeps the exception as its value and is evaluated again once a dependency changes (ported from the signals test "a derived that throws on its first run re-runs when its dependencies change")',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		inc.click();
		read.click();
		assert.deepEqual(logs, ['evaluate 0', 'caught zero', 'caught zero', 'evaluate 1', 'value 1']);
	}
});
