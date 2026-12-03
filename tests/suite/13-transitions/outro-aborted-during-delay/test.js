import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.inout.restart', 'transition.run.delay', 'transition.run.intro-initial-state', 'transition.events.deactivated'],
	description: 'An out: outro aborted during its delay never starts (no outrostart, no outroend, no styles), and its tick function is still called with 1 and 0; the element is kept',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		toggle.click();
		flushSync();
		raf.tick(20);
		assert.equal(p.style.opacity, '');
		assert.deepEqual(logs, []);

		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['tick 1 0']);
		raf.tick(100);
		raf.tick(300);
		assert.deepEqual(logs, ['tick 1 0']);
		assert.equal(target.querySelector('p'), p);
		assert.equal(p.style.opacity, '');
	}
});
