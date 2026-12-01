import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.inout.continue'],
	description: 'When an element with in: and out: is removed during its intro, the intro keeps playing alongside the outro and dispatches introend',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(50);
		toggle.click();
		flushSync();
		logs.length = 0;
		raf.tick(75);
		assert.deepEqual([...logs].sort(), ['in 0.75', 'out 0.75']);
		logs.length = 0;
		raf.tick(100);
		assert.deepEqual(logs.filter((l) => l.startsWith('in')), ['in 1', 'introend']);
		raf.tick(150);
		assert.ok(logs.includes('outroend'));
		assert.equal(target.querySelector('p'), null);
		raf.tick(151);
	}
});
