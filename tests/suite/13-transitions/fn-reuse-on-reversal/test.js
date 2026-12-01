import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.reuse'],
	description: 'Reversing a running bidirectional transition reuses its configuration: neither the parameters nor the function are evaluated again',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		raf.tick(50);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.5');

		// reverse into an outro, then back into an intro
		button.click();
		flushSync();
		raf.tick(60);
		button.click();
		flushSync();
		raf.tick(70);
		assert.deepEqual(logs, ['fn both 100']);
		assert.equal(p.style.opacity, '0.5');
	}
});
