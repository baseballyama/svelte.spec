import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.nullish'],
	description: 'Production mode: null and undefined handlers of capture-suffixed and non-delegated attributes do nothing; a state handler that becomes a function is called, and does nothing again once it is set back to undefined',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const [a] = target.querySelectorAll('button');
		const fire = () => {
			a.click();
			target.querySelector('div').dispatchEvent(new window.Event('ping'));
		};
		fire();
		target.querySelector('.set').click();
		flushSync();
		fire();
		target.querySelector('.unset').click();
		flushSync();
		fire();
		assert.deepEqual(logs, ['now a function']);
	}
});
