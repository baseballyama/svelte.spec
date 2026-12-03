import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.pull', 'reactivity.inv.glitch-free', 'reactivity.inv.derived-value'],
	description: 'Reading a derived after a write, before any flush, returns the value computed from the latest values (deriveds are pulled)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['10 20']);
	}
});
