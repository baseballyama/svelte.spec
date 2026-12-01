import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.delay', 'transition.run.intro-initial-state'],
	description: 'During the delay of an intro the element has the styles of css(0, 1) and tick(0, 1) has been called; the intro starts when the delay has elapsed',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		raf.tick(10);
		toggle.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0');
		assert.deepEqual(logs, ['tick 0 1']);

		raf.tick(59);
		assert.equal(p.style.opacity, '0');
		assert.deepEqual(logs, ['tick 0 1']);

		raf.tick(60);
		assert.ok(logs.includes('introstart'));
		raf.tick(110);
		assert.equal(p.style.opacity, '0.5');

		// let the tick loop end, so that it does not outlive the test
		raf.tick(200);
		raf.tick(201);
	}
});
