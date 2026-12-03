import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.version.derived-keeps-version', 'reactivity.derived.maybe-dirty-check', 'reactivity.inv.equality-cutoff'],
	description: 'A derived re-evaluated to an equal value keeps its version, so reactions that depend on it do not re-run',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [inc, negate] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['evaluate', 'effect true']);
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect true', 'evaluate']);
		negate.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect true', 'evaluate', 'evaluate', 'effect false']);
	}
});
