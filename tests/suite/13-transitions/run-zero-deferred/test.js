import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.zero', 'transition.fn.deferred'],
	description: 'A deferred configuration without delay and duration runs in the microtask of the flush that calls it, after the effects of the flush and before flushSync() returns',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['effect true', 'introstart', 'tick 1 0', 'introend']);

		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['effect false', 'outrostart', 'css 0 1', 'tick 0 1', 'outroend']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
