import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.events', 'transition.events.handlers'],
	description: 'Transition events are CustomEvents that do not bubble and are not cancelable, dispatched with no active reaction',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(100);
		toggle.click();
		flushSync();
		raf.tick(200);
		assert.deepEqual(logs, [
			'introstart true false false null false',
			'introend true false false null false',
			'outrostart true false false null false',
			'outroend true false false null false'
		]);
	}
});
