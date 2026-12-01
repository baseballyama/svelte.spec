import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.order'],
	description: 'The first beforeUpdate call happens synchronously during instantiation, after the reactive statements; onMount and afterUpdate run at the next flush',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['script', ['reactive', 0], 'before', 'mount returned', 'mount', 'after', 'flushed']);
	}
});
