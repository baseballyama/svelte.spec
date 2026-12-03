import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'reactivity.derived.memo'],
	description: 'A write to a source that the latest run of a derived did not read does not re-run the effects that depend on the derived, even when that run happened while another batch was pending (expected failure: the reference keeps the edge of the previous run and re-evaluates the derived). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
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
