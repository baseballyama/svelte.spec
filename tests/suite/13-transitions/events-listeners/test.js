import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.events.handlers', 'transition.run.delay'],
	description: 'Transition events can be observed with addEventListener; start events are dispatched when the delay has elapsed, end events when the run finishes',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(9);
		assert.deepEqual(logs, []);
		raf.tick(10);
		assert.deepEqual(logs, ['introstart']);
		raf.tick(109);
		assert.deepEqual(logs, ['introstart']);
		raf.tick(110);
		assert.deepEqual(logs, ['introstart', 'introend']);
	}
});
