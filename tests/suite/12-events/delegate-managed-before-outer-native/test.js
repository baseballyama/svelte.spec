import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.after-native', 'event.delegate.managed-boundary'],
	description: 'A managed listener between the target and a native listener runs the delegated handlers inside its node before that native listener; the delegated handlers of its own node and further out still run after it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [
			'button onclick',
			'managed middle',
			'native outer',
			'middle onclick',
			'outer onclick'
		]);
	}
});
