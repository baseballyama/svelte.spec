import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.outro-to-intro', 'transition.events.deactivated', 'transition.outro.resume'],
	description: 'An intro that interrupts a bidirectional outro keeps the element, starts at the progress reached and lasts a proportional part of the duration; the outro dispatches no outroend',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		toggle.click();
		flushSync();
		raf.tick(30);
		assert.equal(p.style.opacity, '0.7');

		toggle.click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		raf.tick(45);
		assert.equal(p.style.opacity, '0.85');
		raf.tick(60);
		assert.equal(p.style.opacity, '');
		raf.tick(300);
		assert.deepEqual(logs, ['introstart', 'introend']);
		assert.equal(target.querySelector('p'), p);
	}
});
