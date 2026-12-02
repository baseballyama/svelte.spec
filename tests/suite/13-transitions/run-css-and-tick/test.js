import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-css-and-js
export default defineTest({
	spec: ['transition.run.css', 'transition.run.tick', 'transition.run.intro-initial-state', 'transition.run.fill'],
	description: 'A configuration with both css and tick applies the styles and calls tick with the same progress',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		const div = /** @type {HTMLElement} */ (target.querySelector('div'));
		assert.equal(div.style.scale, '0');
		assert.deepEqual(logs, ['tick 0']);
		raf.tick(50);
		assert.equal(div.style.scale, '0.5');
		assert.equal(logs.at(-1), 'tick 0.5');
		raf.tick(100);
		assert.equal(div.style.scale, '');
		assert.deepEqual(logs.slice(-2), ['tick 1', 'introend']);
	}
});
