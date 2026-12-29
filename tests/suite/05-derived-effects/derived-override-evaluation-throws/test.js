import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override', 'derived.override.reset'],
	description: 'An assignment to a derived whose dependency has changed, and whose evaluation now throws, does not throw and sets the value; the derived is evaluated again when a dependency of that evaluation changes (expected failure). Client and hydrate only: the server runs no effects',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [assign, recover] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect 0']);
		logs.length = 0;
		assign.click();
		flushSync();
		assert.deepEqual(logs, ['read 5', 'effect 5']);
		logs.length = 0;
		recover.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0']);
	}
});
