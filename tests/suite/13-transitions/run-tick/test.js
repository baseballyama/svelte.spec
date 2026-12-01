import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.tick', 'transition.run.u', 'transition.events.order'],
	description: 'tick is called on every animation frame with the progress, and once more with the final progress before the end event',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(0);
		assert.deepEqual(logs, ['p 0 1', 'introstart', 'p 0 1']);

		logs.length = 0;
		raf.tick(25);
		raf.tick(60);
		assert.deepEqual(logs, ['p 0.25 0.75', 'p 0.6 0.4']);

		logs.length = 0;
		raf.tick(100);
		assert.deepEqual(logs, ['p 1 0', 'introend']);

		logs.length = 0;
		toggle.click();
		flushSync();
		raf.tick(100);
		raf.tick(130);
		raf.tick(200);
		assert.deepEqual(logs, ['outrostart', 'p 1 0', 'p 0.7 0.30000000000000004', 'p 0 1', 'outroend']);
	}
});
