import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.inout.restart', 'transition.events.deactivated'],
	description: 'When an element with in: and out: is selected again while its earlier intro is still running, that intro is aborted without introend and a new intro starts from progress 0',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(1);
		raf.tick(30);
		toggle.click();
		flushSync();
		raf.tick(60);
		toggle.click();
		flushSync();

		logs.length = 0;
		raf.tick(61);
		raf.tick(90);
		assert.equal(logs.at(-1), 'in 0.3');
		raf.tick(130);
		assert.equal(logs.at(-1), 'in 0.7');
		raf.tick(160);
		assert.deepEqual(logs.slice(-2), ['in 1', 'introend']);
		raf.tick(250);
		assert.equal(logs.filter((l) => l === 'introend').length, 1);
		assert.ok(target.querySelector('p'));
	}
});
