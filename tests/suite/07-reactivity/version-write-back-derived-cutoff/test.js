import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.version.new-on-change', 'reactivity.version.derived-keeps-version', 'reactivity.inv.equality-cutoff'],
	description: 'A change followed by a change back re-runs the effects that read the source directly, while a derived of the source re-evaluates to an equal value and stops the propagation',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['direct 0', 'derived 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['direct 0', 'derived 0', 'direct 0']);
	}
});
