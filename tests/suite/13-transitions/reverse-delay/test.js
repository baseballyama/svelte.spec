import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.delay'],
	description: 'During the delay of a reversing run, the run being reversed continues; the reversal starts from the progress reached at the end of the delay',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(20);
		raf.tick(70);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.5');

		toggle.click();
		flushSync();
		raf.tick(80);
		assert.equal(p.style.opacity, '0.6');
		raf.tick(90);
		assert.equal(p.style.opacity, '0.7');
		// outro from 0.7 lasts 70ms
		raf.tick(125);
		assert.equal(p.style.opacity, '0.35');
		raf.tick(160);
		assert.equal(target.querySelector('p'), null);
	}
});
