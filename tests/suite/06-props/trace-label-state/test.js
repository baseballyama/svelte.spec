import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.label'],
	description: 'The label expression of $inspect.trace reads and writes reactive variables like any other expression (expected failure: the reference does not compile it, so it sees the internal signal)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true, dev: true },
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const labels = logs.filter((l) => typeof l === 'string' && l.startsWith('label'));
		assert.deepEqual(labels, ['label number 1']);
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
