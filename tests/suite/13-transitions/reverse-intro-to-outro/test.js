import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.intro-to-outro', 'transition.events.deactivated'],
	description: 'An outro that interrupts a bidirectional intro starts at the progress reached and lasts a proportional part of the duration; the intro dispatches no introend',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(40);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.4');

		toggle.click();
		flushSync();
		raf.tick(40);
		assert.equal(p.style.opacity, '0.4');
		raf.tick(60);
		assert.equal(p.style.opacity, '0.2');
		raf.tick(79);
		assert.ok(target.querySelector('p'));
		raf.tick(80);
		assert.equal(target.querySelector('p'), null);
		raf.tick(200);
		assert.deepEqual(logs, ['outrostart', 'outroend']);
	}
});
