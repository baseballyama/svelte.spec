import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.delay', 'transition.run.intro-initial-state', 'transition.run.tick', 'transition.run.fill'],
	description: 'An intro with a delay and no duration is at progress 0 during the delay, then starts and finishes at once when the delay has elapsed, removing its styles',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0');
		assert.deepEqual(logs, ['tick 0 1']);
		raf.tick(49);
		assert.deepEqual(logs, ['tick 0 1']);
		raf.tick(50);
		assert.deepEqual(logs, ['tick 0 1', 'introstart', 'tick 1 0', 'introend']);
		assert.equal(p.style.opacity, '');
	}
});
