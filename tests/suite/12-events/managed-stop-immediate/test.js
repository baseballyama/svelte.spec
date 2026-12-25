import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.stop-managed'],
	description: 'stopPropagation() in the handler of a managed listener lets the later listeners of the node run, stopImmediatePropagation() does not; the delegated handler of the node runs in neither case',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		assert.deepEqual(logs, ['a1', 'a2']);
		logs.length = 0;
		b.click();
		assert.deepEqual(logs, ['b1']);
	}
});
