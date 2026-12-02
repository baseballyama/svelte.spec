import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.css-parse', 'transition.run.css', 'transition.events'],
	description: 'A css function returning the empty string applies no style but the run still plays and finishes; declaration values may contain non-ASCII text',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		const span = /** @type {HTMLElement} */ (target.querySelector('span'));
		raf.tick(25);
		assert.equal(p.getAttribute('style') ?? '', '');
		assert.equal(span.style.fontFamily, 'Ünïcödé');
		assert.equal(span.style.opacity, '0.25');
		assert.deepEqual(logs, []);
		raf.tick(100);
		assert.deepEqual(logs, ['empty introend']);
		assert.equal(span.style.fontFamily, '');
	}
});
