import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'reactivity.derived.memo'],
	description: 'A write to a source that the latest run of a derived did not read does not re-run the effects that depend on the derived, even when that run happened while another batch was pending (expected failure: the reference keeps the edge of the previous run and re-evaluates the derived)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [useA, a] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect 1']);
		useA.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1', 'effect 1']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1', 'effect 1']);
	}
});
