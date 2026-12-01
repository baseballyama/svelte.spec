import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.fresh'],
	description: 'After an intro finishes, the next transition evaluates the parameters and calls the function again',
	kind: 'runtime',
	html: '<button>toggle</button><button>slow</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle, slow] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(100);
		assert.deepEqual(logs, ['fn 100']);

		slow.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['fn 100', 'fn 200']);

		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(150);
		assert.equal(p.style.opacity, '0.75');
	}
});
