import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.events.deactivated'],
	description: 'An intro with a deferred configuration without delay and duration finishes, and dispatches introend, before the outro that is requested in the same flush deactivates it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf, logs }) {
		const [hide, both] = target.querySelectorAll('button');
		logs.length = 0; // the intro of the mount
		hide.click();
		flushSync();
		raf.tick(50);
		assert.deepEqual(logs, ['outrostart']);

		logs.length = 0;
		both.click();
		flushSync();
		raf.tick(51);
		assert.deepEqual(logs, ['introstart', 'introend', 'outrostart']);
		raf.tick(200);
		assert.deepEqual(logs, ['introstart', 'introend', 'outrostart', 'outroend']);
		assert.equal(target.querySelector('p'), null);
	}
});
